import Rule30.CopperPadSwitch

/-! The receiver tests one fixed word on sites zero through eight.
No sample date or externally supplied phase enters that test. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Packet (Has)

def rings (x : Row) := ∃ t, alarm (run x t)
def report (n : Nat) := date n+72

theorem dark (t : Nat) : ¬alarm (run (plate false) t) := by
  intro u
  have f := ((prepared false).block (polarity false)).1 0 t
  exact f (alarmHit u)

theorem arrives : alarm (run (plate true) 72) := by
  have p := ((prepared true).fire (polarity true)).2
  intro i hi
  cases i with
  | zero => exact p.now.1.symm
  | succ i =>
    have a : ∀ k : Fin 8, (0x1b6:Nat).testBit (k.val+1)=(0xadb:Nat).testBit k.val :=
      by decide
    rw [show (0:Int)+↑(i+1:Nat)=0+1+↑i by omega]
    exact (a ⟨i,by omega⟩).trans (p.2 _ (by omega))

theorem overlap {x y : Row} {t : Nat} (a : t≤72) (u : ∀ i≥(-72:Int),x i=y i) :
    alarm (run x t) → alarm (run y t) := by
  intro h i hi
  exact (h i hi).trans (light_cone (fun j l _ => u j (by omega)))

variable (n : Nat) (b : Bool)

theorem silent (t : Nat) : ¬alarm (run (start n false) t) := by
  by_cases e : t≤date n
  · exact noEarly n false t e
  rw [show t=date n+(t-date n) by omega,run_add,standby,restored]
  exact dark _

theorem ringing :
    alarm (run (start n true) (report n)) ∧
    ∀ t<report n, ¬alarm (run (start n true) t) := by
  constructor
  · rw [report,run_add]
    exact overlap (Nat.le_refl _) (fun i l => (active n i l).symm) arrives
  intro t l
  by_cases e : t≤date n
  · exact noEarly n true t e
  rw [show t=date n+(t-date n) by omega,run_add]
  intro f
  have g : t-date n<72 := by unfold report at l;omega
  have a := ((prepared true).fire (polarity true)).1.1 _ g
  exact a.2 (alarmHit (overlap (Nat.le_of_lt g) (active n) f))

theorem verdict : rings (start n b) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨t,e⟩ => silent n t e) Bool.false_ne_true
  exact iff_of_true ⟨_,(ringing n).1⟩ rfl

/-- Diagnostic copy only. Restoring the high at contact suppresses
the expected report. No later behavior is claimed for this copy. -/
theorem veto (t : Nat) (l : t≤72) :
    ¬alarm (run (Tower.trial (run (start n true) (date n)) 31 true) t) := by
  intro a
  apply dark t
  apply overlap l _ a
  intro i v
  unfold Tower.trial
  by_cases e : i=31
  · rw [e,if_pos rfl,polarity];rfl
  rw [if_neg e,active n i v,switched,if_neg e]

end Rule30.Copper.Pad
