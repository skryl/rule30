import Rule30.CouplerReedPanel
import Rule30.CopperFlagResult

/-! Reuse the Flag encoding layout at a deeper strip return. The
seven-link observer gives its first result at S+976 and never
reports on the other branch. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)

variable (q : Setup) (b : Bool)

theorem flagRank (m : 2^600∣q.w) (i : Int) (l : -1268≤i) :
    run (Flag.start q b) (span q) i=Flag.plate q.k b i := by
  have z := deep q m (Flag.rayed q true) i l
  rw [Flag.idle,Flag.restored] at z
  rw [deep q m (Flag.rayed q b) i l,Flag.start,pin]
  by_cases u : i=31
  · subst i;rw [if_pos rfl,Flag.contact]
  rw [if_neg (by omega),←z,Flag.same _ b _ u]

theorem flagPast : Prepared (Flag.start q b) (span q) :=
  approach q (Flag.earlyBlank q b) (Flag.exposed q b)

theorem flagFirst (m : 2^600∣q.w) :
    Onset (report (Flag.start q false)) (span q+976) ∧
    Onset (word (Flag.start q false)) (span q+976) :=
  first (flagPast q false) (Flag.goes q.k).1 (Flag.goes q.k).2 (by decide) (by decide)
    (fun i l => transfer q (flagRank q false m) i (by omega))

theorem flagNever (t : Nat) :
    ¬report (Flag.start q true) t ∧ ¬word (Flag.start q true) t := by
  apply quiet (flagPast q true) (p:=4) _ _ t
  · rw [Flag.idle,Flag.restored]
    exact (Flag.panel _ _).1
  rw [Flag.idle,Flag.restored]
  exact Flag.stays _

theorem flagEvent (m : 2^600∣q.w) :
    ((∃t, report (Flag.start q b) t) ↔ b=false) ∧
    ((∃t, word (Flag.start q b) t) ↔ b=false) := by
  cases b
  · exact ⟨iff_of_true ⟨_,(flagFirst q m).1.1⟩ rfl,iff_of_true ⟨_,(flagFirst q m).2.1⟩ rfl⟩
  exact ⟨iff_of_false (fun ⟨t,g⟩ => (flagNever q t).1 g) (by decide),
    iff_of_false (fun ⟨t,g⟩ => (flagNever q t).2 g) (by decide)⟩

end Rule30.Coupler.Reed
