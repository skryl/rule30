import Rule30.QueueDialFreshRoute

/-! No timeout or first-mismatch search is needed for exhaustion. Equip each existing comparison side with the same six-state saturating counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

/-- The count at the end of logical age s includes the present pulse. -/
def count (m : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => if Wake.seedTime p w≤s+1 ∧ Wake.carry p w (s+1) (m+1)=true
           then min 5 (count m s+1) else count m s

theorem bounded (m s : Nat) : count p w m s≤5 := by
  induction s with
  | zero => rw [count];omega
  | succ s ih => rw [count];split <;> omega

def cycle (n : Nat) := 2^(Wake.before p w n+1)

theorem began (n : Nat) : Wake.seedTime p w≤cycle p w n := by
  rw [cycle,Nat.pow_succ,Wake.seedTime,Nat.mul_comm, Gauge.scale]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  cases n
  · exact Nat.le_refl _
  simp only [Wake.before,Chase.rank,Gauge.rank]
  split <;> omega

theorem tick (n s : Nat) :
    (Wake.seedTime p w≤s+1 ∧ Wake.carry p w (s+1) (Wake.mark p w n+1)=true)
       ↔ cycle p w n ∣ s+1 := by
  have f (l : Wake.seedTime p w≤s+1) := Wake.atTap p w (s+1) _ _
    (Nat.le_trans (Wake.fits p w) l) (Wake.address p w n)
  constructor
  · exact fun h => (f h.1).mp h.2
  intro h
  have l := Nat.le_trans (began p w n) (Nat.le_of_dvd (by omega) h)
  exact ⟨l,(f l).mpr h⟩

theorem value (n s : Nat) :
    count p w (Wake.mark p w n) s=min 5 (s/cycle p w n) := by
  induction s with
  | zero => simp [count]
  | succ s ih =>
    rw [count,Nat.succ_div,ih]
    simp only [tick]
    split <;> omega

def signal (s m : Nat) (old : Option Bool) :=
  count p w m s=Wake.factor old

theorem exactEntry (n : Nat) :
    signal p w (Gauge.age p w n) (Wake.mark p w n) (Wake.last p w n) ↔
      flow p w n=[] := by
  let f := Wake.factor (Wake.last p w n)
  let P := cycle p w n
  have h : P*f=Gauge.front p w n*2 := Wake.units p w n
  have g : 0<P := Nat.pow_pos (by decide)
  have k : f<5 := by
    unfold f
    cases Wake.last p w n with
    | none => decide
    | some b => cases b <;> decide
  obtain ⟨x,u⟩ := Wake.aligned p w n
  change Gauge.age p w n=P*x at u
  rw [signal,value,u,Nat.mul_div_cancel_left _ g]
  change min 5 x=f ↔ _
  constructor
  · intro a
    have y : x=f := by omega
    rw [y,h] at u
    exact Classical.byContradiction fun b => Nat.ne_of_lt (gap p w n b) u.symm
  intro z
  have y : x=f := Nat.eq_of_mul_eq_mul_left g ((u.symm.trans (standard p w n z)).trans h.symm)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
