import Rule30.CompassGrowthCounterCompareEcho

/-!
If the target PC and total are prescribed by a machine invariant,
we can put the original gate itself at the stationary detector.
The target date is independent of the initial split of the total.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (stamp address)
open Fast.Delay (power)

variable {k : Nat} (p : Program k)

def date (q : Label k) (m i loss : Nat) (r : Label k) (s : Nat) :=
  let j := index k m i
  period j*payload p j r s+endPhase j+loss-anchor p q m

def displacement (q : Label k) (m i loss : Nat) (r : Label k) (s : Nat) :=
  date p q m i loss r s-Guard.depth (index k m i)

variable (c : State k) (i : Nat)

theorem traveled (h : 0<i) : extent p c i<stamp p c i := by
  let j := address p c i
  have a : address p c 0<j := by
    unfold j
    induction i with
    | zero => omega
    | succ i ih =>
      have g := (Guard.growth p c i).1
      by_cases e : i=0
      · rw [e];exact Guard.growth p c 0 |>.1
      exact Nat.lt_trans (ih (by omega)) g
  have l : 16*scale (address p c 0)≤scale j := by
    rw [scale,scale,show 16=2^4 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f : 2*period j≤scale j := by
    rw [period,scale,Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b := (range p c 0).2.1
  have y : scale j<absolute p c i := (range p c i).1
  have d : extent p c i<period j := (scales j).1
  unfold absolute at *
  omega

variable {p c i} {loss : Nat} {q : Label k} {m : Nat}

structure Direct (p : Program k) (c : State k) (i loss : Nat) (q : Label k) (m : Nat)
    : Prop extends Valid p c i loss where
  pc : (current p c i).pc=q
  total : Table.total (current p c i)=m
  positive : 0<i

namespace Direct

theorem timing (v : Direct p c i loss q m) :
    date p c.pc (Table.total c) i loss q m=stamp p c i := by
  have f := packed p c i
  have e := v.balance
  have h := anchored p c
  dsimp only at f
  rw [v.pc,v.total] at f
  rw [date,←indexed,←v.fixed]
  unfold absolute at f
  omega

theorem position (v : Direct p c i loss q m) :
    Guard.site p c (displacement p c.pc (Table.total c) i loss q m) i=0 := by
  have h := traveled p c i v.positive
  unfold extent at h
  rw [Guard.site,Guard.port_at p c i v.test,displacement,v.timing,←indexed,←v.fixed]
  omega

end Direct

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
