import Rule30.RecurrentDual

/-!
The finite window used to check both writes and the returning
selector. The marked low and high cells are at 49 and 53 in the
first row and 50 and 54 in the second row, on rays −9 and −5.
-/
namespace Rule30.Recurrent.Dual
open Rule30.Packet Plan.Packed Routing Routing.Op Stride Line

def flip (z i : Nat) (e : Bool) := if e then z ^^^ (1 <<< i) else z

def seed (w : Words) (g e : Bool) := flip (evolve (join 1 19 w.q (word (signal g))) 4) 87 e
def joined (w : Words) (g e : Bool) := join 1 19 w.r (evolve (seed w g e) 9)
def block (w : Words) (g e : Bool) := join 1 874 (prior 46) (evolve (joined w g e) 13)
def atFirst (w : Words) (g e : Bool) := evolve (block w g e) 32
def atLast (w : Words) (g e h k f : Bool) :=
  let z := flip (flip (atFirst w g e) 903 h) 907 k
  flip (evolve z 1) 903 f

def n1 (g : Bool) := if g then 98 else 100
def n2 (g : Bool) := if g then 97 else 103
def n3 (g : Bool) := if g then 922 else 933

def schedule2 (g e : Bool) :=
  parse (if g then if e then "33313" else "3113311" else "33331")

def schedule3 (g e : Bool) := parse
  (if g then if e then "333333333113" else "333333313331"
    else if e then "333331133333" else "333333333113")

def checked (w : Words) (g e : Bool) :=
  checkSteps (evolve (seed w g e) 9) (n1 g) 113 (seed w g e) [true,true,true] &&
  (checkSteps (evolve (joined w g e) 13) (n2 g) (19+n1 g) (joined w g e) (schedule2 g e) &&
  checkSteps (atFirst w g e) (n3 g) (874+n2 g) (block w g e) (schedule3 g e))

def assured (w : Words) (g e h k f : Bool) (s : Phase) (p : List Bool) :=
  (elapsed p == 565) && checkSteps (word s) 102 (n3 g-2) (atLast w g e h k f) p

theorem mark_bit {x : Row} {i : Int} {n a : Nat}
    (u : Has x i n a) (j : Nat) (e : Bool) :
    Has (mark x (i+j) e) i n (flip a j e) := by
  cases e
  · exact u
  · exact changed u _

private theorem timing (g e : Bool) :
    elapsed (schedule2 g e) = 13 ∧ elapsed (schedule3 g e) = 32 := by
  decide +revert +kernel

variable {w : Words} {x y : Row} {g e : Bool}

theorem window (v : w.Valid) (r : w.Ready x y g) (ok : checked w g e = true) :
    Has (seen x e) (-854) (n3 g) (atFirst w g e) := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true] at ok
  have a : Has (Far.emit x e) (-15) 113 (seed w g e) :=
    mark_bit (((Words.present v r).append r.data).after (m:=113) 4 (by decide)) 87 e
  have b := sound a ok.1
  rw [show elapsed [true,true,true] = 9 by decide] at b
  have b' : Has (Recurrent.first (Far.emit x e)) 0 (n1 g) (evolve (seed w g e) 9) := by
    intro i hi
    rw [b _ hi,Recurrent.first]
    congr 1
    omega
  have c := sound ((Words.second v r e).1.append b') ok.2.1
  rw [(timing g e).1] at c
  have c' : Has (position x e) 0 (n2 g) (evolve (joined w g e) 13) := by
    intro i hi
    rw [c _ hi,position,Recurrent.turn]
    congr 1
    omega
  have d := sound ((Words.known v r e).append c') ok.2.2
  rw [(timing g e).2] at d
  intro i hi
  rw [d _ hi,at58]
  congr 1
  omega

theorem reach (r : Has (seen x e) (-854) (n3 g) (atFirst w g e)) (h k f : Bool) :
    Has (passed x e h k f) (-853) (n3 g-2) (atLast w g e h k f) := by
  have a := mark_bit (mark_bit r 903 h) 907 k
  exact mark_bit (a.after (m:=n3 g-2) 1 (by cases g <;> decide)) 903 f

theorem again {s : Phase} {p : List Bool} {h k f : Bool}
    (v : w.Valid) (r : w.Ready x y g) (ok : checked w g e = true)
    (cert : assured w g e h k f s p = true) : At (complete x e h k f) y s := by
  rw [assured,Bool.and_eq_true,beq_iff_eq] at cert
  refine ⟨Words.beyond v r _ _ _ _,?_⟩
  have a := sound (reach (window v r ok) h k f) cert.2
  rw [cert.1] at a
  intro i hi
  rw [a _ hi,complete,settled]
  congr 1
  omega

end Rule30.Recurrent.Dual
