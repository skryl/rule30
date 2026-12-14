import Rule30.WatchHeadCompare

/-!
The left packet retains the two bits up to the collision, as an
endpoint equality. Over each extra 2,048 ticks in the channel it
returns exactly. An induction uses only the still-blank interior.
-/
namespace Rule30.HeadCompare

open Packet (Has evolve agree)

variable {v : Row} {j : Int} {a : Nat} {x y z r e : Bool}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ x y z : Bool,
    evolve (store x y z) 2048 = store x y z ∧
    agree 17 (evolve (store x y z) 981) (near x y z)=true := by
  decide +kernel

private structure Fly (v : Row) (j : Int) (a : Nat) (x y z : Bool) : Prop where
  packet : Has v j 18 (store x y z)
  clear : ∀ i, j+17<i → i<j+17+2*↑(ticks a) → v i=false

private theorem space (h : Fly v j a x y z) :
    Has v j (17+2*ticks a) (store x y z) := by
  intro i hi
  by_cases b : i<18
  · exact h.packet i b
  have p : store x y z<2^18 :=
    (by decide +kernel : ∀ x y z : Bool, store x y z<2^18) x y z
  rw [h.clear _ (by omega) (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right
    (by decide) (by omega)))

private theorem advance (h : Fly v j (a+1) x y z) :
    Fly (run v 2048) (j+2048) a x y z := by
  have f : ticks (a+1)=2048+ticks a := by simp only [ticks,Nat.mul_succ];omega
  have u := length a
  constructor
  · have w := (space h).after 2048 (m:=18) (by omega)
    rw [(table x y z).1] at w
    exact w
  · intro i l g
    apply blank
    intro k lo hi
    exact h.clear k (by omega) (by omega)

private theorem fly (h : Fly v j a x y z) :
    Has (run v (ticks a)) (j+↑(ticks a)) 17 (near x y z) := by
  induction a generalizing v j with
  | zero =>
    exact ((space h).after 981 (m:=17) (by decide)).replace (Nat.le_refl _) (table x y z).2
  | succ a ih =>
    have f : ticks (a+1)=2048+ticks a := by simp only [ticks,Nat.mul_succ];omega
    rw [f,run_add,show j+↑(2048+ticks a:Nat)=j+2048+↑(ticks a) by omega]
    exact ih (advance h)

theorem Path.nearby (h : Path v j a x y z r e) :
    Has (run v (ticks a)) (j+↑(ticks a)) 17 (near x y z) :=
  fly ⟨h.packet,h.clear⟩

end Rule30.HeadCompare
