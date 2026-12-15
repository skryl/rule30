import Rule30.TwoColumnTransferUnit

/-! Lift positive-total paths to larger balances, counting every
additional transfer. -/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

variable {v : State m} {z : Label m}

theorem carry (a : Rate p q 1) (c : Rate (swapped p) r 1) (g : carries p q s)
    (l : ¬stopped p (step p s)) (u : 0<(step p s).x+(step p s).y) (d : Nat) :
    ∃ k, 0<k ∧ linked p q r (step p s) (stateAt p (Height.up s d) k) d := by
  by_cases b : ∃ i, p s.pc=.incY i
  · obtain ⟨i,y⟩ := b
    have t := c.only y (by simpa [stopped,step,y] using l)
    obtain ⟨j,z,w,h⟩ := c.reverse
    rw [t,w] at y
    cases Instr.incY.inj y
    refine ⟨2*d+1,by omega,Or.inr ⟨?_,?_⟩⟩
    · have v : step p s=⟨i,s.x,s.y+1⟩ := by simp [step,t,w]
      rw [v]
      exact ⟨Nat.succ_pos _,Or.inr (Or.inr ⟨z,by simp [swapped,exchange,h]⟩)⟩
    rw [Height.last,bridge w h t]
    simp [step,more,t,w,Nat.add_right_comm]
  refine ⟨1,by decide,Or.inl ⟨keep a g l u (fun i e => b ⟨i,e⟩),?_⟩⟩
  exact Height.shift (n:=1) (fun i e => by rw [show i=0 by omega];exact g.1) d

theorem lift_step (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (g : linked p q r s v d) (l : ¬stopped p (step p s))
    (u : 0<(step p s).x+(step p s).y) :
    ∃ k, 0<k ∧ linked p q r (step p s) (stateAt p v k) d := by
  rcases g with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact carry a c g l u d
  have a0 : Rate (swapped (swapped p)) q 1 := by rw [involution];exact a
  have l0 : ¬stopped (swapped p) (step (swapped p) (exchange s)) := by
    rw [Route.commutes]
    unfold stopped at *
    cases e : p (step p s).pc <;> simp [swapped,exchange,e] <;> contradiction
  obtain ⟨k,t,w⟩ := carry c a0 g l0 (by rw [Route.commutes];simp [exchange,Nat.add_comm];omega) d
  rw [Route.commutes,show Height.up (exchange s) d=exchange (more s d) from rfl,
    Route.swapped_run] at w
  have z := w.flip
  rw [involution] at z
  exact ⟨k,t,z⟩

def warm (p : Table m) (s : State m) (n : Nat) :=
  ∀ i, i≤n → ¬stopped p (stateAt p s i) ∧ 0<(stateAt p s i).x+(stateAt p s i).y

theorem lift_run (a : Rate p q 1) (c : Rate (swapped p) r 1)
    (g : linked p q r s v d) (w : warm p s n) :
    ∃ k, n≤k ∧ linked p q r (stateAt p s n) (stateAt p v k) d := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,g⟩
  | succ n ih =>
    obtain ⟨k,x,y⟩ := ih (fun i e => w i (by omega))
    have u := w (n+1) (Nat.le_refl _)
    rw [Height.last] at u
    obtain ⟨j,r,t⟩ := lift_step a c y u.1 u.2
    refine ⟨k+j,by omega,?_⟩
    rw [Height.last,Height.add]
    exact t

theorem before (u : First.atStep p s h) (l : ¬stopped p (stateAt p s n)) : n<h := by
  apply Nat.lt_of_not_ge
  intro e
  apply l
  have z : stopped p (stateAt p s h) := u.1
  rw [← Nat.add_sub_of_le e,Height.add]
  change stopped p (iterateSource (step p) (stateAt p s h) (n-h))
  rwa [Two.fixed z]

end Rule30.Two.Column.Path.Transfer
