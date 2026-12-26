import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstWire

/-! Full size accounting, including the signed origin
and the binary count at every gap. This is a bound on
representation size. It does not bound the time taken
to compute the addresses. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Succinct (Word)
variable {r : Spine.Frame} {v : Succinct.Seed} {k n : Nat}

theorem charge (v : Succinct.Seed) (o : Int) (u : Literal) :
    (prepend v o u).body.code.length=
      v.body.code.length+37+2*(Spine.gap v o).log2 := by
  simp only [prepend,blockWord,Word.code,Word.zeros,List.length_cons,List.length_nil,
    List.length_append,List.length_ofFn,Succinct.number_length]
  rw [show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  have a : (11:Nat).log2<4 := (Nat.log2_lt (by decide)).mpr (by decide)
  have b : ¬(11:Nat).log2<3 := fun t => (show ¬11<2^3 by decide) ((Nat.log2_lt (by decide)).mp t)
  omega

theorem logBound {n k : Nat} (h : n<128*2^k) : n.log2≤7+k := by
  by_cases e : n=0
  · rw [e];exact Nat.le_trans (Nat.log2_le_self _) (Nat.zero_le _)
  apply Nat.le_of_lt
  apply (Nat.log2_lt e).mpr
  rw [Nat.pow_add];exact h

theorem Aligned.short (h : Aligned r v k) :
    (Spine.gap v (pos r k)).log2≤7+k := by
  apply logBound
  have q : r.left-2*↑(64*2^k:Nat)≤pos r k := h.ready.valid.near k
  have l := h.ready.gap
  rw [Spine.gap,h.start]
  omega

theorem Aligned.cost (h : Aligned r v k) (us : List Literal) (l : k+139*us.length≤n) :
    (build r v k us).body.code.length≤v.body.code.length+us.length*(51+2*n) := by
  induction us generalizing r v k with
  | nil => simp [build]
  | cons u us ih =>
    rw [List.length_cons,Nat.mul_succ] at l
    have q := ih (h.add u) (by omega)
    rw [charge] at q
    have t := h.short
    rw [build,List.length_cons,Nat.succ_mul]
    omega

theorem origin (d : Input) (us : List Literal) :
    (-(seed d us).start).toNat.log2≤7+(141+139*us.length) := by
  have h : (seed d us).start=(board d us).left := ((base d).loaded us).start
  have q := (compiled d us).bound
  rw [show (root d).left= -39 by rfl,pulse,pulse] at q
  apply logBound
  rw [h]
  have t : 0<(2:Nat)^(141+139*us.length) := Nat.pow_pos (by decide)
  omega

theorem cost (d : Input) (us : List Literal) :
    let n := us.length
    (wire d us).length≤354+278*n+n*(333+278*n) := by
  have h := origin d us
  have w := (base d).cost us (Nat.le_refl _)
  have e : (panelWord d).body.code.length=55 := by
    simp only [panelWord,Word.code,List.length_cons,List.length_append,
      Succinct.number_length,List.length_ofFn]
    have u : (40:Nat).log2<6 := (Nat.log2_lt (by decide)).mpr (by decide)
    have w : ¬(40:Nat).log2<5 := fun h => (show ¬40<2^5 by decide) ((Nat.log2_lt (by decide)).mp h)
    omega
  rw [e,show 51+2*(141+139*us.length)=333+278*us.length by omega] at w
  dsimp only
  rw [wire,List.length_append,Succinct.number_length]
  unfold seed at *
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
