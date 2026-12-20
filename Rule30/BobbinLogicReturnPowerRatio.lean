import Rule30.BobbinLogicReturnPowerBarrier

/-! Compare the power support to ordinary survival of just one
letter at the same depth. Every emitted high can contribute at
most one such copy to the survival count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (act below rep)
open Energy (mass alive sum)
open Branch (sec)
open Stack.Countdown (Format Counts)
set_option Elab.async false

def single (n : Nat) := Energy.count n alive [0]

theorem sub (n : Nat) (u v : Tape) :
    Energy.count n alive (u++v)≤Energy.count n alive u+Energy.count n alive v := by
  induction n generalizing u v with
  | zero =>
    rw [Energy.count,Energy.count,Energy.count,alive,alive,alive,Energy.mass.join]
    split <;> split <;> split <;> omega
  | succ n ih =>
    rw [Energy.count,Energy.count,Energy.count,
      ←rotate (Branch.jump u) (fun i => Energy.count n alive (sec v i)),←Energy.sum.add]
    apply Energy.sum.mono
    intro i
    rw [sec,send.append,pre,Affine.endAt i u]
    exact ih ..

theorem mapBound (n : Nat) (w : Tape) :
    sum (fun i => Energy.count n alive (Normal.move i w))≤w.length*single (n+1) := by
  induction w with
  | nil =>
    have z := Energy.count.mono n [] Energy.alive.le
    rw [Energy.count.massEq,show mass []=0 by rfl,Nat.mul_zero] at z
    simp only [Normal.move,List.map_nil,sum,List.length_nil,Nat.zero_mul]
    omega
  | cons d w ih =>
    have e : single (n+1)=sum (fun i => Energy.count n alive [i+d]) := by
      rw [single,Energy.count,rotate d (fun i => Energy.count n alive [i])]
      simp only [(show ∀i : Digit,sec [0] i=[i] by decide)]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans _ (Nat.add_le_add_left ih _)
    rw [e,←Energy.sum.add]
    exact Energy.sum.mono (fun i => sub n [i+d] (Normal.move i w))

theorem union (n : Nat) (u : Tape) :
    Energy.count n alive u≤mass u*single n := by
  cases n with
  | zero =>
    rw [Energy.count,single,Energy.count,show alive [0]=1 by rfl,Nat.mul_one]
    exact Energy.alive.le _
  | succ n =>
    have h := mapBound n (sec u 0)
    simp only [←Normal.uniform,Energy.mass.length] at h
    exact h

variable {f : Format} {h : Nat}

theorem ratio (a : Counts f h) (p : 0<mass f.u) (n : Nat) :
    volume n [0]≤mass (f.l++f.r)*single n :=
  Nat.le_trans (price a p n) (union ..)

/-- An unbounded ratio, even on a subsequence, is sufficient. -/
theorem stop (p : 0<mass f.u) (b : ∀m : Nat,∃n,m*single n<volume n [0]) :
    ¬Counts f h := by
  intro a
  obtain ⟨n,e⟩ := b (mass (f.l++f.r))
  exact Nat.not_le_of_gt e (ratio a p n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
