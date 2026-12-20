import Rule30.BobbinLogicReturnPowerMinimum

/-! A single density question about powers of [0] controls every
action-equivalent countdown, regardless of the controller words or
the productive repetition unit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
open Action (act below rep)
open Energy (mass alive sum)
open Branch (sec)
open Stack.Countdown (Format Counts)
set_option Elab.async false

theorem shifted {a b l : Tape} {n : Nat}
    (e : ∀s : Tape,s.length=n → alive (below b (act l s))≤alive (below a s)) :
    Energy.count n alive b≤Energy.count n alive a := by
  induction n generalizing a b l with
  | zero => exact e [] rfl
  | succ n ih =>
    rw [Energy.count,Energy.count,←rotate (Branch.jump l) (fun i => Energy.count n alive (sec b i))]
    apply Energy.sum.mono
    intro i
    apply ih (l:=sec l i)
    intro s h
    have k := e (i::s) (by rw [List.length_cons,h])
    rw [act,Affine.endAt] at k
    exact k

variable {f : Format} {h : Nat}

theorem guarded (a : Counts f h) (n : Nat) :
    volume n f.u≤Energy.count n alive (f.l++f.r) := by
  apply shifted (l:=f.l)
  intro s _
  by_cases z : mass (below (f.l++f.r) s)=0
  · rw [alive,Stack.Countdown.guarded a s z,if_pos rfl]
    exact Nat.zero_le _
  rw [alive,alive,if_neg z]
  split <;> decide

theorem price (a : Counts f h) (p : 0<mass f.u) (n : Nat) :
    volume n [0]≤Energy.count n alive (f.l++f.r) :=
  Nat.le_trans (minimum n p) (guarded a n)

theorem cost (a : Counts f h) (p : 0<mass f.u) (k r : Nat) (v : 0<r) (d : 2*r≤5^k) :
    r*volume (Energy.window k) [0]≤5^(Energy.window k)*(2*mass (f.l++f.r)) :=
  Nat.le_trans (Nat.mul_le_mul_left r (price a p _)) (Energy.fraction _ k r v d)

/-- Even one violation of the required decay suffices for
a controller-independent obstruction. -/
theorem blocked (p : 0<mass f.u)
    (b : ∀m : Nat,∃k r : Nat,0<r ∧ 2*r≤5^k ∧
      5^(Energy.window k)*m<r*volume (Energy.window k) [0]) : ¬Counts f h := by
  intro a
  obtain ⟨k,r,v,d,l⟩ := b (2*mass (f.l++f.r))
  exact Nat.not_le_of_gt l (cost a p k r v d)

/-- A positive lower bound for the fraction at every depth
would rule out every productive uniform countdown. -/
theorem positive (p : 0<mass f.u) (c : Nat) (b : ∀n : Nat,5^n≤c*volume n [0]) :
    ¬Counts f h := by
  apply blocked p
  intro m
  let r := c*m+1
  refine ⟨2*r,r,Nat.succ_pos _,Nat.le_of_lt (Energy.bound _),?_⟩
  let n := Energy.window (2*r)
  have e := b n
  have d : 0<volume n [0] := by
    apply Classical.byContradiction
    intro h
    have y : volume n [0]=0 := by omega
    rw [y,Nat.mul_zero] at e
    exact Nat.not_le_of_gt (Nat.pow_pos (by decide : 0<5)) e
  have z := Nat.mul_le_mul_right m e
  rw [Nat.mul_right_comm] at z
  exact Nat.lt_of_le_of_lt z (by rw [show r=c*m+1 from rfl,Nat.succ_mul];exact Nat.lt_add_of_pos_right d)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Power
