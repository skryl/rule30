import Rule30.ForwardLoomBobbinGearGates

/-! Uncompressed command positions and initial input pins. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word line)

def field (x : Word) (t : Nat) := (line source x t).head?

theorem peek {x w : Word} {t : Nat} (h : line source x t=w) (d : Nat)
    (e : d<w.length) : field x (t+d)=w[d]? := by
  have a := sweep (x:=w.take d) (y:=w.drop d) (h.trans (List.take_append_drop _ _).symm)
  rw [List.length_take_of_le (Nat.le_of_lt e)] at a
  rw [field,a,←List.head?_drop]
  have p : 0<(w.drop d).length := by rw [List.length_drop];omega
  cases f : w.drop d with
  | nil => rw [f] at p; contradiction
  | cons b r => rfl

theorem localRead {x w : Word} {t : Nat} {i : Index} {gap : Bool} {l : File}
    {c : Cell} {v : Word} (h : line source x t=w)
    (f : w=body i gap l ++ frame i gap c ++ v) (d : Nat) (e : d<15355) :
    field x (t+(budget gap l+d))=(frame i gap c)[d]? := by
  have a : d<(frame i gap c).length := by
    rw [frameSize,size]
    split <;> omega
  have b : budget gap l+d<(body i gap l++frame i gap c).length := by
    rw [List.length_append,bodySize];omega
  have g : budget gap l+d<w.length := by rw [f,List.length_append];omega
  rw [peek h _ g,f,List.getElem?_append_left b,List.getElem?_append_right
    (by rw [bodySize];omega),bodySize,Nat.add_sub_cancel_left]

theorem layout (i : Index) (gap : Bool) (l r : File) (c : Cell) :
    body i gap (l++c::r) ++ trailer i =
    body i gap l ++ frame i gap c ++ (body i gap r++trailer i) := by
  simp only [body,List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem output {x : Word} {t : Nat} {l r : File} {c : Cell}
    (h : atPage x (l++c::r) 1 t) (g : Gate) :
    field x (t+(work l+site g))=some (test g c.a c.b) := by
  have e : ∀j : Gate, site j<15355 := by decide
  exact (localRead h.2 (layout 1 false l r c) _ (e g)).trans (gate c g)

def command (n k j : Nat) (g : Gate) :=
  (15365*n+7659+(61440*n+30630)*k)+(15360*j+site g)

theorem repeated (l r : Pairs) (a b : Bool) (k : Nat) (g : Gate) :
    let z := l++(a,b)::r
    field (seed (regular z)) (command z.length k l.length g)=some (test g a b) := by
  let z := l++(a,b)::r
  have h := runs (regular z) k
  rw [(lengths z).1,(lengths z).2] at h
  have p : regular z=regular l++standard a b::regular r := by
    simp only [z,regular,List.map_append,List.map_cons]
  have v : atPage (seed (regular z)) (regular l++standard a b::regular r) 1
      (15365*z.length+7659+(61440*z.length+30630)*k) := by rw [←p];exact h
  have y := output v g
  rw [same] at y
  exact y

def leftPin (a : Bool) : Word := if a then [] else [false,false]
def rightPin (a : Bool) : Word :=
  if a then [false,false,false,false] else [false,false]

theorem before (a : Bool) :
    (lead 0 a).length+(leftPin a).length=5147 := by
  cases a <;> simp only [lead,↓reduceIte,Bool.false_eq_true,bandSize,half,
    List.length_append,sizes,leftPin] <;> rfl

theorem pairs (a : Bool) :
    ∃x y z : Word,x.length=5147 ∧ y.length=10214 ∧ z.length=2 ∧
      ∀b : Bool,frame 0 true (standard a b)=x++b::(y++(!b)::z) := by
  refine ⟨lead 0 a++leftPin a,rightPin a++tail 0 a++[false,false],[false,false],?_,?_,rfl,?_⟩
  · rw [List.length_append,before]
  · cases a <;> simp only [List.length_append,tail,↓reduceIte,Bool.false_eq_true,bandSize,
      half,sizes] <;> rfl
  intro b
  have s : slot (port 0 a) true b=leftPin a++b::rightPin a := by cases a <;> cases b <;> rfl
  have d : slot 0 true (!b)=[false,false]++(!b)::[false,false] := by cases b <;> rfl
  simp only [frame,standard,s,d,List.append_assoc,List.cons_append]

theorem readPin (c : Cell) (gap : Bool) :
    (frame 0 gap c)[5147]?=some c.b := by
  have e : (lead 0 c.a).length+(leftPin c.a).length=5147 := before _
  rw [frame,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by omega),←e,Nat.add_sub_cancel_left]
  cases c.a <;> cases gap <;> cases c.b <;> rfl

theorem input (l r : File) (c : Cell) :
    field (seed (l++c::r)) (15365*l.length+5147)=some c.b := by
  have h := localRead (x:=seed (l++c::r)) (t:=0) rfl (layout 0 true l r c) 5147 (by decide)
  rw [Nat.zero_add] at h
  exact h.trans (readPin c true)

theorem recovered {x : Word} {t : Nat} {l r : File} {c : Cell}
    (h : atPage x (l++c::r) 0 t) :
    field x (t+(work l+5147))=some c.b :=
  (localRead h.2 (layout 0 false l r c) 5147 (by decide)).trans (readPin c false)

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
