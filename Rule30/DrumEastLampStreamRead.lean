import Rule30.DrumEastLampStreamArchive
import Rule30.Locality

/-! One simultaneous sample on each outgoing ray suffices for a passive
reader at every tick. The initial pair and payload are unknown to the
reader. The pause schedule and eastern exterior are known. -/
namespace Rule30.DrumEast.Lamp.Stream.Archive
open DrumMirror.Rail (shift)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

variable (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (tail : Row)

theorem before (d : Nat → Bool) (j : Nat) (same : ∀i,i<j → s i=d i) :
    prior (program s w) j=prior (program d w) j := by
  rw [program,program,priorCompiled,priorCompiled]
  induction j with
  | zero => rfl
  | succ j ih => rw [build,build,ih (fun i l => same i (by omega)),same j (by omega)]

theorem eastern (d : Nat → Bool) (j : Nat) (same : ∀i,i<j → s i=d i) :
    ∀i : Int,siteOf w j<i → row (program s w) a b tail i=row (program d w) a b tail i := by
  intro i hi
  rw [row,row,shift,shift]
  by_cases neg : i- -12<0
  · have z := before s w d j same
    have lo : source (prior (program s w) j)<i- -12 := by
      rw [source,priorLength]
      have t : phase (program s w) j+110=clock w j := programDates s w .rear j
      unfold siteOf at hi
      omega
    rw [strip _ a b tail j (action s w j) _ (by omega) neg,
      strip _ a b tail j (action d w j) _ (by rw [← z];omega) neg,← z]
    exact eastOfSource _ _ _ _ lo neg
  rw [base,base,if_neg neg,if_neg neg]

/-- Cancel the evolution of a baseline with zero at this source
and identical cells to its east. -/
def recover (y baseline : Row) (r : Int) (t : Nat) :=
  xor (y (r+t)) (run baseline t (r+t))

theorem recoverOne {x z : Row} {r : Int} (t : Nat) (zero : z r=false)
    (same : ∀i,r<i → x i=z i) : recover (run x t) z r t=x r := by
  unfold recover
  cases h : x r with
  | false =>
    have e : run x t (r+t)=run z t (r+t) := by
      apply light_cone
      intro i lo _
      by_cases p : r=i
      · subst i
        exact h.trans zero.symm
      exact same i (by omega)
    rw [e,Bool.xor_self]
  | true =>
    have e : Rightmost x z r := ⟨by rw [h,zero];decide,same⟩
    exact (show ∀u v : Bool,u≠v → xor u v=true by decide) _ _ (e.after t).1

def second (y : Row) (tail : Row) (t : Nat) :=
  recover y (row (fun _ => (.gate 12,0)) false false tail) 219 t

def first (y : Row) (tail : Row) (t : Nat) :=
  recover y (row (fun _ => (.gate 12,0)) false (second y tail t) tail) 209 t

private theorem fixed (p q : Program) (a b : Bool) (tail : Row) (i : Int) (h : 0≤i) :
    row p a b tail i=row q a b tail i := by
  simp only [row,shift,base,if_neg (show ¬i- -12<0 by omega)]

theorem secondRead (p : Program) (t : Nat) : second (run (row p a b tail) t) tail t=b := by
  unfold second
  let q : Program := fun _ => (.gate 12,0)
  refine (recoverOne (x:=row p a b tail) t (inputs q false false tail).2 ?_).trans
    (inputs p a b tail).2
  intro i hi
  exact (only p a b tail false false i (by omega) (by omega)).trans (fixed p q false false tail i (by omega))

theorem firstRead (p : Program) (t : Nat) : first (run (row p a b tail) t) tail t=a := by
  rw [first,secondRead]
  let q : Program := fun _ => (.gate 12,0)
  refine (recoverOne (x:=row p a b tail) t (inputs q false b tail).1 ?_).trans
    (inputs p a b tail).1
  intro i hi
  by_cases k : i=219
  · subst i
    exact (inputs p a b tail).2.trans (inputs q false b tail).2.symm
  exact (only p a b tail false b i (by omega) k).trans (fixed p q false b tail i (by omega))

/-- This function takes just one physical sample at each stage.
The baseline is a computation on the recovered prefix. -/
def decode (w : Nat → Nat) (a b : Bool) (tail y : Row) (t : Nat) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | k+1 =>
    let d := decode w a b tail y t k
    fun i => if i=k then recover y (row (program d w) a b tail) (siteOf w k) t else d i

theorem decoded (t k : Nat) :
    let y := run (row (program s w) a b tail) t
    ∀i,decode w a b tail y t k i=if i<k then s i else false := by
  dsimp only
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    intro i
    rw [decode]
    dsimp only
    by_cases p : i=k
    · subst i
      rw [if_pos rfl,if_pos (Nat.lt_succ_self _)]
      let d := decode w a b tail (run (row (program s w) a b tail) t) t k
      refine (recoverOne (x:=row (program s w) a b tail) t
        ((literal d w a b tail k).trans ?_) ?_).trans (literal s w a b tail k)
      · unfold d
        rw [ih,if_neg (by omega)]
      apply eastern
      intro i l
      unfold d
      rw [ih,if_pos l]
    rw [if_neg p,ih]
    split <;> split <;> first | rfl | omega

def stepPair (v : Bool) (x : Bool × Bool) := (x.2,xor v (x.1 && x.2))

theorem prefixState (d : Nat → Bool) (j : Nat) (same : ∀i,i<j → s i=d i) :
    state (program s w) a b j=state (program d w) a b j := by
  induction j with
  | zero => rw [state,state]
  | succ j ih =>
    have g : state (program s w) a b (j+1)=stepPair (s j) (state (program s w) a b j) := transition s w a b j
    have k : state (program d w) a b (j+1)=stepPair (d j) (state (program d w) a b j) := transition d w a b j
    refine g.trans (Eq.trans ?_ k.symm)
    exact congr (congrArg stepPair (same j (by omega))) (ih (fun i l => same i (by omega)))

theorem prefixValue (d : Nat → Bool) (j : Nat) (same : ∀i,i≤j → s i=d i) :
    value s w a b j=value d w a b j := by
  have h := prefixState s w a b d (j+1) (fun i l => same i (by omega))
  exact congrArg Prod.snd ((transition s w a b j).symm.trans (h.trans (transition d w a b j)))

def read (w : Nat → Nat) (tail y : Row) (t j : Nat) :=
  let u := first y tail t
  let v := second y tail t
  value (decode w u v tail y t (j+1)) w u v j

/-- At any one tick, two initial probes and n more probes recover all
n computed writes. The reader runs outside the active orbit. -/
theorem simultaneous (t j : Nat) :
    let x := row (program s w) a b tail
    let z := read w tail (run x t) t j
    z=run x (event s w j) (siteOf w j+event s w j) ∧
    z=Penta.Tern.lamp x (phase (program s w) (j+2)+17) := by
  dsimp only [read]
  rw [firstRead,secondRead,generated]
  have u := (activeReturn s w a b tail j).2.2.2.2.2
  rw [generated] at u
  rw [u]
  suffices h : value (decode w a b tail (run (row (program s w) a b tail) t) t (j+1))
      w a b j=value s w a b j from ⟨h,h⟩
  symm
  apply prefixValue
  intro i l
  rw [decoded,if_pos (by omega)]


/-- Equality of exactly the two startup samples and a finite sequence
of ray samples suffices for the corresponding answer. -/
theorem sparse {y z : Row} (t j : Nat)
    (u : y (219+t:Int)=z (219+t:Int)) (v : y (209+t:Int)=z (209+t:Int))
    (h : ∀i,i≤j → y (siteOf w i+t)=z (siteOf w i+t)) :
    read w tail y t j=read w tail z t j := by
  have r : second y tail t=second z tail t := by rw [second,second,recover,recover,u]
  have l : first y tail t=first z tail t := by rw [first,first,r,recover,recover,v]
  have e (a b : Bool) (k : Nat) (hk : k≤j+1) :
      decode w a b tail y t k=decode w a b tail z t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [decode,decode,ih (by omega)]
      funext i
      dsimp only
      rw [recover,recover,h k (by omega)]
  rw [read,read,l,r,e _ _ _ (Nat.le_refl _)]

/-! Every sequence of computed values can be realized, for either
setting of both startup bits. The next source cancels the product of
the previous two desired outputs. -/
def history (a b : Bool) (d : Nat → Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | j+2 => d j

def needed (a b : Bool) (d : Nat → Bool) (j : Nat) :=
  xor (d j) (history a b d j && history a b d (j+1))

theorem realizes (d : Nat → Bool) (j : Nat) :
    value (needed a b d) w a b j=d j := by
  have h (k : Nat) : state (program (needed a b d) w) a b k=
      (history a b d k,history a b d (k+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [transition,value,ih,needed]
      dsimp only
      rw [show ∀x y : Bool,xor (xor x y) y=x by decide]
      rfl
  rw [value,h,needed]
  dsimp only
  exact (show ∀x y : Bool,xor (xor x y) y=x by decide) _ _

def patch (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (n : Nat) : Row := fun i =>
  if siteOf w (n+1)≤i then row (program s w) a b (fun _ => false) i else false

theorem support (n : Nat) (i : Int) (h : i<siteOf w (n+1) ∨ 698≤i) :
    patch s w a b n i=false := by
  unfold patch
  split
  · exact exterior _ _ _ _ i (by omega)
  rfl

private theorem order {i k : Nat} (h : i≤k) : siteOf w k≤siteOf w i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : clock w i≤clock w (i+d) := by
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc,clock];omega
  unfold siteOf
  omega

/-- One finite patch between blank backgrounds, with no changes
during evolution. Each of the n answers appears on a generated ray
and at the active lamp. Any later row also suffices for the sparse
readout of every answer. -/
theorem finite (n j : Nat) (l : j<n) :
    let x := patch s w a b n
    let k := phase (program s w) (j+2)+17
    let t := event s w j
    run x t (siteOf w j+t)=value s w a b j ∧ Penta.Tern.lamp x k=value s w a b j ∧
      ∀u,read w (fun _ => false) (run x u) u j=value s w a b j := by
  let x := patch s w a b n
  let y := row (program s w) a b (fun _ => false)
  have same (t : Nat) (i : Int) (h : siteOf w (n+1)+t≤i) :
      run x t i=run y t i := by
    apply light_cone
    intro v lo _
    rw [show x=patch s w a b n by rfl,patch,if_pos (by omega)]
  have e := order w (i:=j) (k:=n+1) (by omega)
  dsimp only
  refine ⟨(same _ _ (by omega)).trans (generated s w a b (fun _ => false) j),?_,?_⟩
  · have u := (activeReturn s w a b (fun _ => false) j).2.2.2.2.2
    rw [generated] at u
    refine Eq.trans ?_ u
    have q := order w (i:=j+2) (k:=n+1) (by omega)
    rw [siteOf,siteOf,← programDates s w .rear (j+2)] at q
    unfold Penta.Tern.lamp
    apply same
    unfold siteOf program
    omega
  intro u
  have t := (simultaneous s w a b (fun _ => false) u j).1
  rw [generated] at t
  refine Eq.trans ?_ t
  apply sparse
  · exact same _ _ (by unfold siteOf;omega)
  · exact same _ _ (by unfold siteOf;omega)
  intro i hi
  have h := order w (i:=i) (k:=n+1) (by omega)
  exact same _ _ (by omega)


/-! The archive and the moving packet can be tested separately at the
boundary following an active write. The active packet then ignores the
entire archive. An alternate archive is read indefinitely. -/
def boundary (s : Nat → Bool) (w : Nat → Nat) (j : Nat) :=
  39*phase (program s w) (j+1)

def graft (x y : Row) (r : Int) (t : Nat) : Row := fun i =>
  if r+t≤i then run y t i else run x t i

def preserved (s : Nat → Bool) (w : Nat → Nat) (a b : Bool) (j : Nat) (z : Row) :=
  let p := program s w
  let q := state p a b (j+1)
  Live p (j+1) (shift z (12+18*(phase p (j+1):Int))) q.1 q.2

theorem untouched (j : Nat) (y : Row) :
    let x := row (program s w) a b tail
    preserved s w a b j (graft x y (siteOf w j) (boundary s w j)) := by
  let p := program s w
  let x := row p a b tail
  let z := graft x y (siteOf w j) (boundary s w j)
  have low (i : Int) (l : i<690) :
      shift z (12+18*(phase p (j+1):Int)) i=Recurrent.frame (base p a b tail) (3*phase p (j+1)) i := by
    have e : phase p j+110=clock w j := programDates s w .rear j
    have q : phase p (j+1)=phase p j+220+100*w j := rfl
    have t : boundary s w j=39*phase p (j+1) := rfl
    rw [shift,show z=graft x y (siteOf w j) (boundary s w j) by rfl,graft,
      if_neg (by unfold siteOf;omega),show x=row p a b tail by rfl,row,DrumMirror.Rail.shifted,
      Recurrent.frame]
    exact Roll.atSame (by omega) (by omega)
  intro x k
  have h := active p a b tail (j+1) k
  constructor
  · intro i l u
    exact (low i (by omega)).trans (h.tape i l u)
  intro i l
  exact (h.data i l).trans (low (0+i) (by omega)).symm

theorem permanent (j : Nat) (x : Row) (t u i : Nat) (l : i≤j) :
    let y := row (program s w) a b tail
    let z := graft x y (siteOf w j) t
    read w tail (run z u) (t+u) i=value s w a b i := by
  let y := row (program s w) a b tail
  let z := graft x y (siteOf w j) t
  have h (r : Int) (e : siteOf w j≤r) :
      run z u (r+(t+u:Nat))=run y (t+u) (r+(t+u:Nat)) := by
    rw [run_add]
    apply light_cone
    intro v lo hi
    rw [show z=graft x y (siteOf w j) t by rfl,graft,if_pos (by omega)]
  have g := (simultaneous s w a b tail (t+u) i).1
  rw [generated] at g
  refine Eq.trans ?_ g
  apply sparse
  · exact h 219 (by unfold siteOf;omega)
  · exact h 209 (by unfold siteOf;omega)
  intro k d
  exact h _ (order w (by omega))

private theorem oneCell {x y : Row} {r : Int} (h : Rightmost x y r) (t : Nat) :
    graft x y r t=Recurrent.toggle (run x t) (r+t) := by
  have e := h.after t
  funext i
  rw [graft,Recurrent.toggle]
  by_cases u : i=r+t
  · subst i
    rw [if_pos (by omega),if_pos rfl]
    exact (show ∀a b : Bool,a≠b → b=(!a) by decide) _ _ e.1
  rw [if_neg u]
  split
  · exact (e.2 i (by omega)).symm
  rfl

/-- A single toggle of the newest archived cell changes exactly the last
answer among the writes so far, for every future readout. At the same
instant the entire moving register and its future program remain live. -/
theorem separation (j : Nat) :
    let x := row (program s w) a b tail
    let t := boundary s w j
    let z := Recurrent.toggle (run x t) (siteOf w j+t)
    preserved s w a b j z ∧ ∀u i,i≤j →
      read w tail (run z u) (t+u) i=if i=j then !(value s w a b i) else value s w a b i := by
  let d : Nat → Bool := fun i => if i=j then !(s i) else s i
  let x := row (program s w) a b tail
  let y := row (program d w) a b tail
  have matchBefore (i : Nat) (l : i<j) : s i=d i := (if_neg (by omega : i≠j)).symm
  have diff : Rightmost x y (siteOf w j) := by
    refine ⟨?_,eastern s w a b tail d j matchBefore⟩
    unfold x y
    rw [literal,literal,show d j= !(s j) from if_pos rfl]
    cases s j <;> decide
  dsimp only
  rw [← oneCell diff]
  refine ⟨untouched s w a b tail j y,?_⟩
  intro u i l
  refine (permanent d w a b tail j x (boundary s w j) u i l).trans ?_
  by_cases hit : i=j
  · subst i
    rw [if_pos rfl,value,value,← prefixState s w a b d j matchBefore,show d j= !(s j) from if_pos rfl]
    exact (show ∀a b : Bool,xor (!a) b= !(xor a b) by decide) _ _
  rw [if_neg hit]
  exact (prefixValue s w a b d i (fun k e => matchBefore k (by omega))).symm


/-! A sharp upper bound for the live interface. Fix the unread
instructions and the pauses. The entire future sequence of register
samples, pins, lamps and ports carries exactly the current two bits. -/
def travel (p : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 660+300*(p j).2+travel p (j+1) n

def observe (p : Program) (j : Nat) (x : Row) (n : Nat) :=
  let y := Recurrent.frame x (travel p j n)
  (Recurrent.frame y 45 11,y 518,run (Recurrent.frame y 51) 8 11,
    Recurrent.frame y 579 517,Recurrent.frame y 660 518)

variable {p : Program} {j : Nat} {x y : Row} {m n u v : Bool}

private theorem nowAt (h : Live p j x m n) :
    observe p j x 0=(m,n,m,effect (p j).1 m n,effect (p j).1 m n) := by
  have q := ((h 0).data 518 (by decide)).symm.trans (Gate.cell m n)
  rw [observe,travel,Recurrent.frame_zero]
  rw [h.pin,h.emit,h.port,h.stored]
  exact congrArg (fun b => (m,b,m,effect (p j).1 m n,effect (p j).1 m n)) q

private theorem advanceAt (p : Program) (j : Nat) (x : Row) (k : Nat) :
    observe p j x (k+1)=observe p (j+1) (Recurrent.frame x (660+300*(p j).2)) k := by
  rw [observe,travel,Recurrent.frame_add]
  rfl

theorem equivalent (h : Live p j x m n) (e : Live p j y u v) :
    observe p j x=observe p j y ↔ (m,n)=(u,v) := by
  constructor
  · intro t
    have z := congrFun t 0
    rw [nowAt h,nowAt e] at z
    exact congrArg (fun r : Bool × Bool × Bool × Bool × Bool => (r.1,r.2.1)) z
  intro d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  clear d
  funext k
  induction k generalizing j x y m n with
  | zero => rw [nowAt h,nowAt e]
  | succ k ih =>
    rw [advanceAt,advanceAt]
    exact ih h.advance e.advance

theorem capacity (p : Program) (j count : Nat) (rows : Nat → Row)
    (live : ∀i,i<count → ∃m n,Live p j (rows i) m n)
    (distinct : ∀i k,i<k → k<count → observe p j (rows i)≠observe p j (rows k)) :
    count≤4 := by
  let key := fun i => 2*(observe p j (rows i) 0).1.toNat+(observe p j (rows i) 0).2.1.toNat
  have small (i : Nat) : key i<4 := by
    unfold key
    have := Bool.toNat_le (observe p j (rows i) 0).1
    have := Bool.toNat_le (observe p j (rows i) 0).2.1
    omega
  obtain ⟨i,k,l,h,t⟩ := Cascade.duplicate 4 key small
  by_cases big : 4<count
  · obtain ⟨m,n,r⟩ := live i (by omega)
    obtain ⟨u,v,e⟩ := live k (by omega)
    unfold key at t
    rw [nowAt r,nowAt e] at t
    apply False.elim
    apply distinct i k l (by omega)
    apply (equivalent r e).mpr
    exact (show ∀m n u v : Bool,2*m.toNat+n.toNat=2*u.toNat+v.toNat → (m,n)=(u,v) by decide)
      m n u v t
  omega

end Rule30.DrumEast.Lamp.Stream.Archive
