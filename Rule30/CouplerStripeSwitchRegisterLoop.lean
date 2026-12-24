import Rule30.CouplerStripeSwitchRegisterHold

/-! The actual receiver, control path and word recur together
on the same orbit. This bound covers exact replay of unchanged
instructions, with no claim that the race reprograms itself. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Race

variable (r : Race) (w : Nat) (m : Row)

def bound := place w (4*(r.invert+r.whenTrue+r.whenFalse+r.hold+1))

theorem finite (j : Nat) (u : r.bound w≤j) : r.program w j=none := by
  have q : ∀i,i<4*(r.invert+r.whenTrue+r.whenFalse+r.hold+1) → place w i<j := by
    intro i l
    exact Nat.lt_of_lt_of_le (up w _ _ l) u
  have b := q (4*r.invert) (by omega)
  have c := q (4*r.whenTrue+1) (by omega)
  have d := q (4*r.whenFalse+2) (by omega)
  have e := q (4*r.hold+3) (by omega)
  rw [program,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem edge : 980≤offset (r.bound w) := by
  have b : 1≤r.bound w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  unfold offset
  omega

theorem outside (j : Int) (u : j<305-↑w ∨ offset (r.bound w)≤j) :
    r.seed w m j=background j := by
  have b := r.edge w
  unfold seed load
  split
  · exact Arrival.remote (r.finite w) j (by omega)
  rw [idle,if_neg (by omega)]

def period := 490*2^(980*r.bound w+w-305)

theorem positive : 0<r.period w := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem loop : Cycle (r.seed w m) (305-↑w) (r.period w) := by
  have a : Shared (offset (r.bound w)) (r.seed w m) background :=
    fun j u => r.outside w m j (.inr u)
  have c := (periodic a).extend (980*r.bound w+w-305)
  have e := r.edge w
  unfold offset at *
  rw [show (980:Int)*↑(r.bound w)-↑(980*r.bound w+w-305:Nat)=305-↑w by omega] at c
  exact c

theorem every (k t : Nat) :
    Shared (305-↑w) (right (r.seed w m) (r.period w*k+t)) (right (r.seed w m) t) :=
  ((r.loop w m).times k).later t

end Race

end Rule30.WriteChain.Switch.Register
