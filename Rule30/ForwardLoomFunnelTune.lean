import Rule30.ForwardLoomFunnelClock

/-! A calibration on the bare carrier only. Consecutive samples
differ by the contribution of one raw input digit. Neither an
installed tape nor a run of the cyclic tag system is required. -/
namespace Rule30.ForwardLoom.Funnel.Tune
open Rotor.Front.Pair.Compass.Queue

variable (a j : Nat)

def sample (i : Nat) := ref.row (a+2^j*i) (ref.tap (j+9))
def rising (i : Nat) := !(sample a j i) && sample a j (i+1)
def slotAt (n : Nat) := Odometer.first (rising a j) n
def slot := slotAt a j 1024
def bias := 2^j*slot a j

theorem opposite (i : Nat) : sample a j (i+512)=(!sample a j i) := by
  rw [sample,sample,Nat.mul_add,←Nat.add_assoc,
    show 2^j*512=2^(j+9) by rw [Nat.pow_add]]
  exact Bool.eq_not_of_ne (ref.front _ (j+9)).1

theorem choose (n : Nat) (hi : 1024≤n) : rising a j (slotAt a j n)=true := by
  rw [←Bool.not_eq_false]
  intro x
  have h := Odometer.first_spec (rising a j) n
  have l : slotAt a j n=n := h.2.2 x
  have g (k : Nat) (a0 : sample a j k=false) (w : Nat) (q : k+w≤1024) :
      sample a j (k+w)=false := by
    induction w with
    | zero => exact a0
    | succ w ih =>
      have z : rising a j (k+w)=false := h.2.1 _ (show k+w<slotAt a j n by omega)
      simpa only [rising,ih (by omega),Bool.not_false,Bool.true_and] using z
  cases u : sample a j 0 with
  | false => exact Bool.false_ne_true ((g 0 u 512 (by decide)).symm.trans
      ((opposite a j 0).trans (by rw [u];rfl)))
  | true =>
    have v := opposite a j 0
    rw [u] at v
    exact Bool.false_ne_true ((g 512 v 512 (by decide)).symm.trans
      ((opposite a j 512).trans (by rw [show sample a j 512=false from v];rfl)))

theorem lit (r : Nat) (z : rising a j r=true) (v : Bool) :
    ref.row (2^j*r+a+(if v then 2^j else 0)) (ref.tap (j+9))=v := by
  rw [rising,Bool.and_eq_true,Bool.not_eq_true'] at z
  cases v
  · rw [show 2^j*r+a+(if false then 2^j else 0)=a+2^j*r by
      simp [Nat.add_comm]]
    exact z.1
  rw [show 2^j*r+a+(if true then 2^j else 0)=a+2^j*(r+1) by
    simp only [if_true,Nat.mul_succ];omega]
  exact z.2

theorem contact (v : Bool) :
    ref.row (bias a j+a+(if v then 2^j else 0)) (ref.tap (j+9))=v :=
  lit a j (slot a j) (choose a j 1024 (Nat.le_refl _)) v

end Rule30.ForwardLoom.Funnel.Tune
