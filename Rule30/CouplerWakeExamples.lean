import Rule30.CouplerWakeClock

/-! Arbitrarily late contacts on ordinary orbits. The variable delay
in these examples comes from the distance to the one-bit sender. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Repetition
namespace Wake

variable {x : Row} {b : Int} {t : Nat}

theorem Ready.date (h : Ready x b) (a : First x b t) :
    ∃ i, Contact x b i ∧ (i+9=t ∨ i+3=t) := by
  have e : ∃ i, Low x b i := by
    apply Classical.byContradiction
    intro r
    have f := h.forever (fun i v => r ⟨i,v⟩) 0 t
    exact f (by simpa using a.1)
  obtain ⟨_,r⟩ := e
  obtain ⟨i,c⟩ := r.earliest
  have f := h.first c
  have g : arrival i=t := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      exact fun q => f.2 t q a.1
    · apply Nat.le_of_not_lt
      exact fun q => a.2 _ q f.1
  exact ⟨i,c,by have u := c.1.1; unfold arrival at g; omega⟩

def span (m : Nat) := 7+13*m

def pair (m : Nat) (a : Bool) := install (41*↑(span m)) a

theorem loaded (m : Nat) (a : Bool) : Ready (pair m a) 0 := by
  have west := downstream (panel (41*↑(span m)) a).1 (6+13*m)
  rw [show 41*↑(span m)-41*↑(6+13*m:Nat)=(41:Int) by unfold span; omega] at west
  have l : Lower (pair m a) 41 10 := west.phase (by omega)
  refine ⟨by simpa using l.west,?_⟩
  have table : ∀ i : Fin 8,
      (0x16:Nat).testBit i.val=ground 10 (40-i.val) := by decide +kernel
  intro i hi
  rw [show (0:Int)+1+↑i=41-↑(40-i:Nat) by omega,l]
  exact table ⟨i,hi⟩

theorem late (m : Nat) :
    ∃ i, m<i ∧ Contact (pair m false) 0 i ∧
      (i+9=975+1677*m ∨ i+3=975+1677*m) := by
  have u := ((panel (41*↑(span m)) false).send (contact _ _) (span m)).1
  rw [Int.sub_self] at u
  obtain ⟨i,h,r⟩ := (loaded m false).date u
  unfold span at r
  exact ⟨i,by omega,h,by omega⟩

theorem never (m t : Nat) : ¬Low (pair m true) 0 t := by
  intro f
  have e := (loaded m true).correct.mpr ⟨t,f⟩
  have r := (origin (span m) true).mp e
  contradiction

end Wake
end Rule30.Coupler
