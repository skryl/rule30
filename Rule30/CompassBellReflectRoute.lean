import Rule30.CompassBellReflectWalk

/-!
The comparison operands can be written as two unary streams using
one bit of routing state. Scan right to left. Write one mark on the
selected side at every token. Toggle sides at D. Finish with one
more mark on the last selected side. This statement concerns the
operands. The existing western compiler for the physical patch
still has to compile its control stream.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def route : Bits → Bool × Bits
  | [] => (false,[])
  | x::xs =>
    let (b,out) := route xs
    (if x then b else !b,b::out)

def routed (xs : Bits) := (route xs).1::(route xs).2

theorem fold_route (xs : Bits) (m n : Nat) :
    xs.foldl count (m,n) =
      ((route xs).2.count true+(if (route xs).1 then n else m),
       (route xs).2.count false+(if (route xs).1 then m else n)) := by
  induction xs generalizing m n with
  | nil => simp [route]
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases x <;> simp only [count,if_true,Bool.false_eq_true,if_false] <;> rw [ih]
    all_goals cases h : (route xs).1 <;> simp [route,h,List.count_cons] <;> omega

theorem routing (xs : Bits) :
    tally xs=((routed xs).count true,(routed xs).count false) := by
  rw [tally,fold_route]
  cases h : (route xs).1 <;> simp [routed,h,List.count_cons]

theorem routing_size (xs : Bits) : (routed xs).length=xs.length+1 := by
  suffices (route xs).2.length=xs.length by simp [routed,this]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [route,ih]

theorem routed_counts (w : Bits) : counts w =
    ((routed (extract w)).count true,(routed (extract w)).count false) :=
  routing _

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
