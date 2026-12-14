import Rule30.CompassTriadBound

/-!
Rotate the phases of an arbitrary three-entry target so that
the designated instruction has color two. Record the ending
phase and all colors of ones in the original order.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

open Plan (Target Slot erase)

def tint (t : Target) (h : t.prog.size=3) (q : t.Phase) : P :=
  (Fin.cast h q)+(2-Fin.cast h t.mark)

def index (t : Target) (h : t.prog.size=3) (a : P) : t.Phase :=
  Fin.cast h.symm (a-(2-Fin.cast h t.mark))

theorem painted (t : Target) (h : t.prog.size=3) (q : t.Phase) :
    index t h (tint t h q)=q := by
  have g : ∀ i j : P, i+j-j=i := by decide
  rw [index,tint,g]
  rfl

theorem colorMark (t : Target) (h : t.prog.size=3) (q : t.Phase) :
    tint t h q=2 ↔ q=t.mark := by
  have g : ∀ i : P, i+(2-i)=2 := by decide
  constructor
  · intro e
    rw [←painted t h q,←painted t h t.mark,e]
    rw [tint,g]
  rintro rfl
  rw [tint,g]

theorem later (t : Target) (h : t.prog.size=3) (q : t.Phase) :
    tint t h (t.inc q)=tint t h q+1 := by
  have g : ∀ i j : P, i+1+j=i+j+1 := by decide
  have f : (Fin.cast h (t.inc q):P)=(Fin.cast h q)+1 := by
    apply Fin.ext
    simp [Target.inc,Fin.val_add,h]
  rw [tint,tint,f,g]

def encode : P → List Bool → State
  | p, [] => (p,[])
  | p, b::w =>
    let y := encode (p+1) w
    (y.1,if b then p::y.2 else y.2)

def table (t : Target) (h : t.prog.size=3) : Table where
  move a := (encode 0 (t.prog.rules (index t h a))).1
  rule a := (encode 0 (t.prog.rules (index t h a))).2

def view (t : Target) (h : t.prog.size=3) (s : t.Frame) :=
  encode (tint t h s.q) (erase s.cells)

theorem joinedAt (p : P) (u w : List Bool) :
    encode p (u++w)=
      ((encode (encode p u).1 w).1,(encode p u).2++(encode (encode p u).1 w).2) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [encode,ih,List.cons_append]

theorem shifted (p q : P) (w : List Bool) :
    encode (p+q) w=(p+(encode q w).1,(encode q w).2.map (p+·)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [encode,shift,ih] <;> rfl

theorem spawn (t : Target) (h : t.prog.size=3) (q : t.Phase) (p : P) :
    encode p (t.prog.rules q)=
      (p+(table t h).move (tint t h q),child (table t h) p (tint t h q)) := by
  have e := shifted p 0 (t.prog.rules q)
  rw [addZero] at e
  simp only [table,child,painted]
  exact e

theorem reads (t : Target) (h : t.prog.size=3) (q : t.Phase) (u : List Slot) :
    t.sees q u=true ↔ 2∈(encode (tint t h q) (erase u)).2 := by
  induction u generalizing q with
  | nil => simp [Target.sees,erase,encode]
  | cons a u ih =>
    cases a with
    | none => exact ih q
    | some b =>
      change ((q == t.mark && b) || t.sees (t.inc q) u)=true ↔
        2∈(encode (tint t h q) (b::erase u)).2
      cases b <;> simp [ih,encode,later,eq_comm (a:=(2:P)),colorMark]

end Rule30.Rotor.Front.Pair.Compass.Triad
