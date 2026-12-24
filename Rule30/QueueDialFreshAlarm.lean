import Rule30.QueueDialFreshRoute

/-! An ungated run accepts by a positive pulse. The read-only observer never needs a negative test on all possible report stations before taking the next step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

/-- Physical time and selected pair side of a positive report. -/
def hit (n m t : Nat) :=
  ∃s a r old d,path p w n s a r old ∧ report p w a s old m d ∧ t=Wake.clock s (m/2)+d

def halts := ∃n m t,hit p w n m t

def date (n : Nat) := Wake.clock (Gauge.age p w n) (index p w n/2)+Gauge.front p w n*2

theorem first (n m t : Nat) (h : ∀i<n,flow p w i≠[]) :
    hit p w n m t ↔ flow p w n=[] ∧ m=index p w n ∧ t=date p w n := by
  constructor
  · rintro ⟨s,a,r,old,d,q,k,l⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (route p w n _ _ _ _ h).mp q
    obtain ⟨z,rfl,rfl⟩ := (test p w n m d).mp k
    exact ⟨z,rfl,l⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨_,_,_,_,_,(route p w n _ _ _ _ h).mpr ⟨rfl,rfl,rfl,rfl⟩,
    (test p w n _ _).mpr ⟨z,rfl,rfl⟩,rfl⟩

theorem exactStop : halts p w ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨n,m,t,q⟩
    apply Classical.byContradiction
    intro g
    have k (i : Nat) (_ : i<n) : flow p w i≠[] := fun h => g ⟨i,h⟩
    exact g ⟨n,((first p w n m t k).mp q).1⟩
  intro e
  obtain ⟨n,s,m,r,old,q,g⟩ := (Wake.exhausts p w).mpr e
  obtain ⟨h,rfl,rfl,rfl,rfl⟩ := (Wake.route p w n _ _ _ _).mp q
  exact ⟨n,_,_,(first p w n _ _ h).mpr ⟨(Wake.expired p w n).mp g,rfl,rfl⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Penta.CM.input p s) ↔ Two.CM.Terminates p s :=
  (exactStop ..).trans (Penta.CM.terminates p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
