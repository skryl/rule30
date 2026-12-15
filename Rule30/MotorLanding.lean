import Rule30.MotorLandingEncoding

/-! The marker receives a signed bit at an unbounded distance, with no
intervention. The agreement of all earlier lower rays includes the
entire prehistory of the actual target, even in the presence of
unrelated bits following the remote input. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Signal (heard matchAt)

variable (n : Nat) (a b : Bool) (w : Nat → Bool)

theorem history (v : Nat → Bool) (e f : Bool) (u : Nat) (le : u≤time n) (i : Int)
    (hi : i≤ray n+↑u) :
    run (seed n a b w) u i=run (seed n e f v) u i := by
  have h := same_low (low n a b w) (driven n a b w) u le (i-↑u) (by omega)
  have g := same_low (low n e f v) (driven n e f v) u le (i-↑u) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at h g
  exact h.trans g.symm

theorem loaded :
    Armed (run (seed n a b w) (time n+1)) (head (ray n) (time n)) (a ^^ b) :=
  armed (low n a b w) (driven n a b w)

theorem route :
    let x := seed n a b w
    let t := time n+1
    let j := head (ray n) (time n)
    run x (time n) (ray n+↑(time n))=true ∧
    run x t (j+36)=(a ^^ b) ∧ run x t (j+37)=true ∧
    run x (t+11) (j+27)=(a ^^ b) := by
  have h := write (low n a b w) (driven n a b w)
  dsimp only
  rw [show head (ray n) (time n)+36=ray n+↑(time n+1:Nat) by unfold head;omega,
    show head (ray n) (time n)+37=ray n+1+↑(time n+1:Nat) by unfold head;omega,
    run_add _ (time n+1) 11]
  exact ⟨h.1,h.2.1,h.2.2,decision (loaded n a b w)⟩

theorem alarm : heard (seed n a b w) ↔ (a ^^ b)=true :=
  detection (low n a b w) (driven n a b w) (space _)

theorem silent_before (u : Nat) (le : u≤time n) : ¬ matchAt (seed n a b w) u :=
  quiet (low n a b w) (space _) (by omega)

theorem complete (s : List Bool) : heard (machine.row (encode n a b s)) ↔ (a ^^ b)=true := by
  rw [encoded,alarm]

/-- The addresses and lower bounds on detection time are unbounded.
Each comparison uses the very same initialization except for one bit. -/
theorem unbounded (m : Nat) :
    ∃ n, (m:Int)<site n-ray n ∧
      (∀ i : Int, i≠site n → seed n false false w i=seed n false true w i) ∧
      (∀ u≤m, ¬ matchAt (seed n false true w) u) ∧
      heard (seed n false true w) ∧ ¬heard (seed n false false w) := by
  have d := timing m
  refine ⟨m,by omega,single m false w,fun u le => silent_before _ _ _ _ _ (by omega),
    (alarm _ _ _ _).mpr rfl,?_⟩
  rw [alarm]
  decide

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
