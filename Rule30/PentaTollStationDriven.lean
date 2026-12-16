import Rule30.PentaTollStationStock

/-! The sender may be any film satisfying the local update
with a preloaded return line. Every interval between two
admissions is an ordinary Rule 30 evolution. -/
namespace Rule30.Penta.Toll.Station
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} {u : Driver Q} {m : Film}

def Driver.extra (u : Driver Q) (m : Film) (t : Nat) :=
  u.shared.voltage m t || initialMask u.D u.preload t

def prior (m : Film) (k : Nat) :=
  if k=0 then m 0 else step (m (period*k-1))

structure Driven (u : Driver Q) (m : Film) : Prop where
  row : m 0=u.board
  update : ∀t i,m (t+1) i=(step (m t) i || (decide (i= -1) && u.extra m (t+1)))

namespace Driven

theorem interior (u : Driver Q) (m : Film) (k j : Nat) (a : 0<j) (b : j<period) :
    u.extra m (period*k+j)=false := by
  have e : initialMask u.D u.preload (period*k+j)=false := by
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨i,r,_⟩ := (initialMask_iff _ u.pos _ _).mp g
    unfold period at *
    omega
  rw [Driver.extra,Line.voltage,Nat.mul_add_mod,Nat.mod_eq_of_lt b,if_neg (by omega),e]
  rfl

theorem within (g : Driven u m) (k j : Nat) (a : j<period) :
    m (period*k+j)=run (m (period*k)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,run,←ih (by omega)]
    funext i
    rw [g.update,Nat.add_assoc,interior u m _ _ (by omega) a]
    simp

theorem advance (g : Driven u m) (k : Nat) :
    prior m (k+1)=run (m (period*k)) period := by
  rw [prior,if_neg (by omega),Nat.mul_succ,show period*k+period-1=period*k+69536 by
    unfold period;omega,g.within _ _ (by unfold period;decide)]
  rfl

theorem start (u : Driver Q) (m : Film) : u.extra m 0=false := by
  rw [Driver.extra,Line.voltage,Nat.zero_div,if_neg (by
    intro e;exact u.shared.none e.2),initialMask,Nat.zero_div,low]
  simp

theorem atTurn (g : Driven u m) (k : Nat) :
    m (period*k)=raise (prior m k) (u.extra m (period*k)) := by
  by_cases q : k=0
  · rw [q,Nat.mul_zero,prior,if_pos rfl,start,off]
  have e : period*k-1+1=period*k := by unfold period;omega
  funext i
  have h := g.update (period*k-1) i
  rw [e] at h
  rw [prior,if_neg q,raise,h]
  by_cases a : i= -1 <;> simp [a]

end Driven
end Rule30.Penta.Toll.Station
