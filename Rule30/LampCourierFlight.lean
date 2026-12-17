import Rule30.LampCourierRoute

/-!
On each flight the remote destination is the leading difference
between copies that differ only at the sending site. This statement
applies before any diagnostic substitution at the destination.
-/
namespace Rule30.Quick.LampCourier
open LampHop (Front keep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem front (u : Row) (j : Int) (d : Nat) :
    Front (run (LampHop.set u j false) d) (run (LampHop.set u j true) d) (j+↑d) := by
  induction d with
  | zero =>
    refine ⟨by simp [run,LampHop.set],?_⟩
    intro i l
    rw [run,run,LampHop.set,LampHop.set,if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    rw [run,run,show j+↑(n+1)=j+↑n+1 by omega]
    exact ih.advance

/-- Change the sending cell alone. At the first possible arrival
tick the received bit changes, while every site farther east agrees. -/
def Sends (u : Row) (j : Int) (d : Nat) (f : Bool → Bool) :=
  ∀ b, run (LampHop.set u j b) d (j+↑d)=f b

private theorem sends {u : Row} {j : Int} {d : Nat} {f : Bool → Bool}
    (r : run u d (j+↑d)=f (u j)) (p : f false≠f true) : Sends u j d f := by
  have q := (front u j d).1
  have k : run (LampHop.set u j (u j)) d (j+↑d)=f (u j) := by rw [keep,r]
  unfold Sends
  intro b
  cases v : u j <;> rw [v] at k <;> cases b
  · exact k
  · rw [k] at q
    cases a : f false <;> cases c : f true <;>
      cases e : run (LampHop.set u j true) d (j+↑d) <;> simp_all
  · rw [k] at q
    cases a : f false <;> cases c : f true <;>
      cases e : run (LampHop.set u j false) d (j+↑d) <;> simp_all
  exact k

variable (a b c : Bool)

/-- The first launch and relay carry identical bits. -/
theorem outwardOne : Sends (run (initial a) 1) 5 20 id := by
  apply sends _ (by decide)
  rw [←run_add,(source a).value]
  exact (first a).2

theorem outwardTwo : Sends (run (one a b) 188) 5 326 id := by
  apply sends _ (by decide)
  rw [←run_add,(receiver a b).value]
  exact second a b

/-- The third launch is the output of an actual NAND instruction on
site two. The distant bit has the opposite polarity. -/
theorem outwardThree : Sends (run (two a b c) 2665) 2 4512 Bool.not := by
  have k := (operation a b c).1.2.2.2.2.1
  rw [←run_add,(operation a b c).2] at k
  apply sends _ (by decide)
  rw [←run_add,show 2665=2658+7 by decide,k]
  exact third a b c

end Rule30.Quick.LampCourier
