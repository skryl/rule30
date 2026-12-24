import Rule30.QueueDialFreshMove

/-! Immediate three-way report on the currently occupied side. No reader default for a missing return is used. Only the input load and true-bit appends still use the rear gauge. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

def report (n s m : Nat) (a : Option Bool) :=
  ∃r old,path p w n s m r old ∧ read p w s m old=a

theorem output (n s m : Nat) (a : Option Bool) :
    report p w n s m a ↔ (∀i<n,flow p w i≠[]) ∧ s=Gauge.age p w n ∧
      m=mark p w n ∧ (flow p w n).head?=a := by
  constructor
  · rintro ⟨r,old,h,g⟩
    obtain ⟨f,rfl,rfl,rfl,rfl⟩ := (route p w n _ _ _ _).mp h
    rw [result] at g
    exact ⟨f,rfl,rfl,g⟩
  rintro ⟨f,rfl,rfl,rfl⟩
  exact ⟨_,_,(route p w n _ _ _ _).mpr ⟨f,rfl,rfl,rfl,rfl⟩,result p w n⟩

def stopped (t : Nat) := ∃n s m,report p w n s m none ∧ t=Wake.clock s (m/2)
def halts := ∃t,stopped p w t

theorem detects (n s m : Nat) :
    report p w n s m none ↔
      (∀i<n,flow p w i≠[]) ∧ s=Gauge.age p w n ∧ m=mark p w n ∧ flow p w n=[] := by
  rw [output]
  simp only [List.head?_eq_none_iff]

theorem single (t v : Nat) (h : stopped p w t) (k : stopped p w v) : t=v := by
  obtain ⟨n,s,m,g,rfl⟩ := h
  obtain ⟨i,u,a,y,rfl⟩ := k
  obtain ⟨f,rfl,rfl,x⟩ := (detects p w n _ _).mp g
  obtain ⟨b,rfl,rfl,z⟩ := (detects p w i _ _).mp y
  rcases Nat.lt_trichotomy n i with l|l|l
  · exact False.elim (b _ l x)
  · rw [l]
  exact False.elim (f _ l z)

theorem empties : halts p w ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨t,n,s,m,h,_⟩
    exact ⟨n,((detects p w n _ _).mp h).2.2.2⟩
  intro e
  obtain ⟨n,s,m,r,old,q,g⟩ := (Wake.exhausts p w).mpr e
  obtain ⟨h,rfl,rfl,rfl,rfl⟩ := (Wake.route p w n _ _ _ _).mp q
  exact ⟨_,n,_,_,(detects p w n _ _).mpr ⟨h,rfl,rfl,(Wake.expired p w n).mp g⟩,rfl⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Penta.CM.input p s) ↔ Two.CM.Terminates p s :=
  (empties ..).trans (Penta.CM.terminates p s)

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
