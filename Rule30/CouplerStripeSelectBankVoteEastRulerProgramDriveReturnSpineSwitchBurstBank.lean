import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstPatch

/-! Compile arbitrarily many separate words at the final
orbit's rank addresses. An appended word keeps all prior
addresses and contents, including the guard each needs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def load (r : Spine.Frame) (k : Nat) : List Literal → Spine.Frame
  | [] => r
  | u::us => load (put r k u) (k+139) us

structure Bank (r s : Spine.Frame) (k : Nat) (us : List Literal) : Prop where
  next : Ready s (k+139*us.length)
  same : Shared (pos r k+1) s.row r.row
  prior : ∀i,i≤k → pos s i=pos r i
  active : ∀i (l : i<us.length),Installed s (k+139*i) us[i]
  bound : r.left+2*↑(pulse 64 k)≤s.left+2*↑(pulse 64 (k+139*us.length))

variable {x y : Row} {r s : Spine.Frame} {k : Nat} {o : Int}
  {u : Literal} {us : List Literal}

theorem Bank.cons (h : Ready r k) (a : Bank (put r k u) s (k+139) us) :
    Bank r s k (u::us) := by
  have e : k+139*(u::us).length=k+139+139*us.length := by
    rw [List.length_cons,Nat.mul_succ];omega
  have v := (h.advance u).1
  have z := v.gap
  change pos (put r k u) (k+139)+128<pos r k-10 at z
  have p := (h.advance u).2
  have w := a.prior k (by omega)
  have b : Shared (pos (put r k u) k-9) s.row (put r k u).row := by
    rw [p k (Nat.le_refl _)]
    exact fun i l => a.same i (by omega)
  refine ⟨?_,fun i l => (a.same i (by omega)).trans (Burst.same r.row (pos r k) u i l),
    fun i l => (a.prior i (by omega)).trans (p i l),?_,?_⟩
  · rw [e];exact a.next
  · intro i l
    cases i with
    | zero => exact (h.install u).keep a.next.valid b w
    | succ i =>
      rw [show k+139*(i+1)=k+139+139*i by rw [Nat.mul_succ];omega]
      exact a.active i (by simpa using l)
  rw [e]
  have t := h.valid.near k
  change r.left-2*↑(pulse 64 k)≤pos r k at t
  have j := a.bound
  have l : (put r k u).left=pos r k-10 := rfl
  rw [l] at j
  have d : pulse 64 k*4≤pulse 64 (k+139) := by
    rw [pulse,pulse,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by decide)
  have t₁ : 64≤pulse 64 k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega

theorem compile (h : Ready r k) (us : List Literal) : Bank r (load r k us) k us := by
  induction us generalizing r k with
  | nil =>
    simp only [load,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨h,fun _ _ => rfl,fun _ _ => rfl,fun _ l => False.elim (by simp at l),
      Int.le_refl _⟩
  | cons u us ih =>
    rw [load]
    exact Bank.cons h (ih (h.advance u).1)

theorem split (r : Spine.Frame) (k : Nat) (us vs : List Literal) :
    load r k (us++vs)=load (load r k us) (k+139*us.length) vs := by
  induction us generalizing r k with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,load,ih,load,
      show k+139*(u::us).length=k+139+139*us.length by
        rw [List.length_cons,Nat.mul_succ];omega]

theorem independent (h : Ready r k) (us vs : List Literal) :
    let a := load r k us
    let b := load r k (us++vs)
    let d := k+139*us.length
    pos b d=pos a d ∧ Shared (pos a d+1) b.row a.row := by
  have p := compile (compile h us).next vs
  dsimp only
  rw [split]
  exact ⟨p.prior _ (Nat.le_refl _),p.same⟩

theorem pin (h : Ready r k) (us vs : List Literal) (u : Literal)
    (j : Nat) (l : j<10) :
    let a := load r k us
    let b := load r k (us++u::vs)
    b.row (pos a (k+139*us.length)-9+↑j)=u.val.testBit j := by
  have p := compile (compile h us).next (u::vs)
  dsimp only
  rw [split,←p.prior _ (Nat.le_refl _)]
  exact (p.active 0 (by simp)).input j l

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
