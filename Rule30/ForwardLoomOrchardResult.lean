import Rule30.ForwardLoomOrchardSelect
import Rule30.CompassTriadFinite

/-! The two independent physical arguments select a clock outcome.
Both source outcomes permit arbitrarily many nonempty sweeps.
The jobs in the physical row reconstruct one generated tape only. -/
namespace Rule30.ForwardLoom.Orchard
open Rotor.Front.Pair.Compass.Triad (numbers)
open Beacon (date halts)
open Watched.Control.Seven.Edge.Sound (Break Rings alarmBit Failed)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three two verdict)

variable {N d a b k : Nat}

theorem source (u : a<N) (v : b<N) (d : Nat) :
    halts (word N d a b) ↔ a≤b :=
  (outcome (tapeOrder u v d)).trans (by simp)

theorem consumed (u : a<N) (v : b<N) (q : a≤b) (d : Nat) :
    let xs := slots N d a b
    Break (install N d a b) (date (left N d a)) ∧
    (CTS.halted (Beacon.Source.atStep (begin xs) (cost xs d)) ∧
      ∀i<cost xs d,¬CTS.halted (Beacon.Source.atStep (begin xs) i)) ∧
    (CTS.halted (rounds (begin xs) (18+2*d)) ∧
      ∀i<18+2*d,¬CTS.halted (rounds (begin xs) i)) := by
  have h := tapeOrder u v d
  rw [decide_eq_true q] at h
  exact ⟨(positive u q d).report,firstHalt h,firstRound h⟩

theorem persistsForever (u : a<N) (v : b<N) (q : b<a) (d : Nat) :
    let xs := slots N d a b
    Rings (install N d a b) ∧ ¬halts (word N d a b) ∧
    ∀j,rounds (begin xs) (4+2*j)=even (repeats d) ∧
      rounds (begin xs) (4+2*j+1)=odd (repeats d) := by
  have h := tapeOrder u v d
  rw [decide_eq_false (by omega : ¬a≤b)] at h
  exact ⟨(negative v q d).never,endless h,productive h⟩

theorem intrinsic (u : a<N) (v : b<N) (d : Nat) :
    let x := install N d a b
    let w := word N d a b
    (alarmBit.eventually x ↔ halts w) ∧ (Failed x ↔ halts w) ∧
    ((∃t,three x t) ↔ halts w) ∧ ((∃t,two x t) ↔ halts w) := by
  dsimp only
  rw [source u v]
  by_cases q : a≤b
  · have r := positive u q d
    have e := verdict r.1.armed
    have f := iff_of_true (show alarmBit.eventually (install N d a b)
      from ⟨_,r.report.first.1⟩) q
    exact ⟨f,iff_of_true r.report.failed q,e.1.trans f,e.2.trans f⟩
  have r := negative v (show b<a by omega) d
  have e := verdict r.1.armed
  have f := iff_of_false r.never.safe.1 q
  exact ⟨f,iff_of_false r.never.safe.2 q,e.1.trans f,e.2.trans f⟩

/-- A deterministic one-way protocol which sees the complete first
mask, then gives a single message to a receiver with the complete
second mask, must permit at least N distinct messages. This is a
bound for that split of the input. -/
theorem messages (N d k : Nat) (send : Row → Nat) (recv : Nat → Row → Bool)
    (bound : ∀i<N,send (maskA N d i)<k)
    (exactly : ∀i<N,∀j<N,recv (send (maskA N d i)) (maskB N d j)=true ↔
      Failed (install N d i j)) : N≤k := by
  apply numbers (fun i => send (maskA N d i)) N k bound
  intro i j a b h
  have test (r s : Nat) (u : r<N) (v : s<N) :
      recv (send (maskA N d r)) (maskB N d s)=true ↔ r≤s :=
    (exactly _ u _ v).trans ((intrinsic u v d).2.1.trans (source u v d))
  apply Nat.le_antisymm
  · apply (test i j a b).mp
    rw [h]
    exact (test j j b b).mpr (Nat.le_refl j)
  apply (test j i b a).mp
  rw [←h]
  exact (test i i a a).mpr (Nat.le_refl i)

end Rule30.ForwardLoom.Orchard
