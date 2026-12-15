import Rule30.ForwardLoomStrike

/-! On the sensitive positive split, the second pass places
the E in the low half of the cycle. -/
namespace Rule30.SparseTag.Strike
open Depth (Walk)

def beginLine (b : Bool) := if b then [D,D,D,D] else [D,D,D]
def main (n : Nat) := output n true++([D]++output n (!(parity n true)))
def bodies (m n : Nat) (b : Bool) := front b++(side m++([D]++side n))
def payload (n : Nat) (b : Bool) : Bits :=
  [true,false,false,false]++stream (beginLine b++main n)

theorem opener (n : Nat) (b : Bool) :
    Pass 0 (front b++side (n+b.toNat)) (level (parity n true))
      (beginLine b++output n true) False := by
  cases b
  · exact app ((check 0 [D,D,D]).iff (by decide +kernel)) (thirds n true)
  exact app (u:=[D,D,U,D,D]) (x:=side n) ((check 0 [D,D,U,D,D]).iff (by decide +kernel)) (thirds n true)

theorem divider (s : Bool) : Pass (level s) [D] (level (!s)) [D] False := by
  cases s
  · exact (check 0 [D]).iff (by decide +kernel)
  exact Lift.copies D

theorem second (n : Nat) (b : Bool) :
    Pass 0 (bodies (n+b.toNat) n b) 0 (beginLine b++main n) False := by
  have g := thirds n (!(parity n true))
  rw [same] at g
  rw [bodies,main,←List.append_assoc,←List.append_assoc (beginLine b)]
  exact app (opener n b) (app (divider _) g)

theorem third (xs : Line) :
    Walk (atPhase 0 (token none++stream xs)) 3
      (atPhase 3 ([true,false,false,false]++stream xs)) := by
  refine ⟨rfl,?_⟩
  intro i h f
  have z := congrArg Fin.val f.1
  have t : i=3 := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> exact z
  omega

theorem finish (n : Nat) (b : Bool) :
    Walk (atPhase 0 (stream (nextLine (n+b.toNat) n b)))
      ((stream (bodies (n+b.toNat) n b)).length+3) (atPhase 3 (payload n b)) := by
  have e : nextLine (n+b.toNat) n b=bodies (n+b.toNat) n b++[none] := by
    simp only [nextLine,bodies,List.append_assoc]
  rw [e,stream_append]
  exact (Walk.sweep (second n b) (token none)).compose (third _)

theorem sideLength (m : Nat) : (side m).length=3*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [side,List.length_append,ih,show triple.length=3 from rfl];omega

theorem extra (n : Nat) (b : Bool) :
    (stream (Select.line (Offset.fields (n+b.toNat) n) b)).length+
    (stream (bodies (n+b.toNat) n b)).length+3=98*n+42*b.toNat+73 := by
  rw [lineSize,Select.lineEq,List.length_append,List.length_cons,Books.tail,List.length_append,
    Offset.frameCount,Offset.width,lineSize,bodies,List.length_append,List.length_append,
    List.length_append,sideLength,sideLength,show Select.lead.length=2 from rfl]
  cases b <;> simp [front] <;> omega

end Rule30.SparseTag.Strike
