import Rule30.SuccinctComplexNor

/-! A NOR circuit compiler for a table of wire addresses. It builds
both subtrees of the selector before reading the address bit. -/
namespace Rule30.Succinct.Complex.Nor.Mux
set_option maxHeartbeats 3500000
set_option Elab.async false

theorem append (p q : Program) (h : List Bool) :
    visit (p++q) h=visit q (visit p h) := by
  induction p generalizing h with
  | nil => rfl
  | cons g p ih => rw [List.cons_append,visit,visit,ih]

theorem grow (p : Program) (h : List Bool) : (visit p h).length=h.length+p.length := by
  induction p generalizing h with
  | nil => rfl
  | cons g p ih =>
    rw [visit,ih,List.length_append,List.length_singleton,List.length_cons];omega

theorem extra (h : List Bool) (b : Bool) (i : Nat) (l : i<h.length) :
    read (h++[b]) i=read h i := by rw [read,List.getElem?_append_left l];rfl

theorem newest (h : List Bool) (b : Bool) : read (h++[b]) h.length=b := by
  rw [read,List.getElem?_append_right (by omega),Nat.sub_self];rfl

theorem stable (p : Program) (h : List Bool) (i : Nat) (l : i<h.length) :
    read (visit p h) i=read h i := by
  induction p generalizing h with
  | nil => rfl
  | cons g p ih => rw [visit,ih _ (by simp;omega),extra _ _ _ l]

def gate (n i a b : Nat) : Program := [(i,i),(i,a),(n,b),(n+1,n+2)]

theorem select (h : List Bool) (i a b : Nat)
    (li : i<h.length) (la : a<h.length) (lb : b<h.length) :
    read (visit (gate h.length i a b) h) (h.length+3)=
      (if read h i then read h b else read h a) := by
  let u := h++[fire h (i,i)]
  let v := u++[fire u (i,a)]
  let w := v++[fire v (h.length,b)]
  have hu : u.length=h.length+1 := by simp [u]
  have hv : v.length=h.length+2 := by simp [v,hu]
  have hw : w.length=h.length+3 := by simp [w,hv]
  change read (w++[fire w (h.length+1,h.length+2)]) _=_
  rw [←hw,newest,fire]
  have t : read w (h.length+1)=fire u (i,a) := by
    rw [show w=v++[fire v (h.length,b)] from rfl,extra _ _ _ (by omega)]
    rw [←hu]
    exact newest _ _
  have r : read w (h.length+2)=fire v (h.length,b) := by rw [←hv];exact newest _ _
  simp only [t,r,fire]
  have g : read v h.length=fire h (i,i) := by
    rw [show v=u++[fire u (i,a)] from rfl,extra _ _ _ (by omega)]
    exact newest _ _
  have y : read v b=read h b :=
    (extra u _ _ (by omega : b<u.length)).trans (extra _ _ _ lb)
  rw [g,y,fire]
  simp only [u,extra _ _ _ li,extra _ _ _ la]
  cases read h i <;> cases read h a <;> cases read h b <;> rfl

def width : Nat → Nat
  | 0 => 2
  | d+1 => width d + width d + 4

theorem count (d : Nat) : width d + 4=6*2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [width,Nat.pow_succ,←Nat.mul_assoc];omega

theorem pos (d : Nat) : 0<width d := by cases d <;> rw [width] <;> omega

abbrev Wires := List Bool → Nat

def endAt (n d : Nat) := n+width d-1

def tree : Nat → Nat → Nat → Wires → Program
  | 0, _, n, w => [(w [],w []),(n,n)]
  | d+1, i, n, w =>
    tree d (i+1) n (fun v => w (false::v)) ++
    tree d (i+1) (n+width d) (fun v => w (true::v)) ++
    gate (n+width d+width d) i (endAt n d) (endAt (n+width d) d)

theorem size (d i n : Nat) (w : Wires) : (tree d i n w).length=width d := by
  induction d generalizing i n w with
  | zero => rfl
  | succ d ih =>
    rw [tree,List.length_append,List.length_append,ih,ih,width]
    rfl

def Reads (h : List Bool) : Nat → List Bool → Prop
  | _, [] => True
  | i, b::v => i<h.length ∧ read h i=b ∧ Reads h (i+1) v

theorem keep (p : Program) {h v : List Bool} {i : Nat} (e : Reads h i v) :
    Reads (visit p h) i v := by
  induction v generalizing i with
  | nil => trivial
  | cons b v ih =>
    obtain ⟨l,g,r⟩ := e
    exact ⟨by rw [grow];omega,(stable _ _ _ l).trans g,ih r⟩

theorem output (h v : List Bool) (i : Nat) (w : Wires)
    (e : Reads h i v) (l : w v<h.length) :
    read (visit (tree v.length i h.length w) h) (endAt h.length v.length)=read h (w v) := by
  induction v generalizing h i w with
  | nil =>
    rw [List.length_nil,tree,visit,visit,visit]
    let a := h++[fire h (w [],w [])]
    have d : endAt h.length 0=a.length := by simp [endAt,width,a]
    rw [d,newest,fire]
    change (!(read a h.length || read a h.length))=_
    have t : read a h.length=fire h (w [],w []) := newest _ _
    rw [t,fire];simp
  | cons b v ih =>
    obtain ⟨ri,bi,er⟩ := e
    let d := v.length
    let p := tree d (i+1) h.length (fun x => w (false::x))
    let q := tree d (i+1) (h.length+width d) (fun x => w (true::x))
    let u := visit p h
    let t := visit q u
    have hu : u.length=h.length+width d := by rw [show u=visit p h from rfl,grow];unfold p;rw [size]
    have ht : t.length=h.length+width d+width d := by
      rw [show t=visit q u from rfl,grow,hu];unfold q;rw [size]
    have a := pos d
    have k := select t i (endAt h.length d) (endAt (h.length+width d) d)
      (by omega) (by unfold endAt;omega) (by unfold endAt;omega)
    rw [ht,show read t i=b from
      (stable q u i (by omega)).trans ((stable p h i ri).trans bi)] at k
    rw [List.length_cons,tree,append,append]
    have z : endAt h.length (d+1)=h.length+width d+width d+3 := by rw [endAt,width];omega
    rw [z]
    refine k.trans ?_
    cases b with
    | false =>
      rw [if_neg (by decide)]
      exact (stable q u _ (by unfold endAt;omega)).trans
        (ih h _ (fun x => w (false::x)) er l)
    | true =>
      rw [if_pos rfl]
      have f := ih u _ (fun x => w (true::x)) (keep p er) (by dsimp only;omega)
      rw [hu] at f
      exact f.trans (stable p h _ l)

end Rule30.Succinct.Complex.Nor.Mux
