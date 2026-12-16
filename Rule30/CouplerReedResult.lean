import Rule30.CouplerReedEncode

/-! The deeper clock executes the same generated-marker commands.
The read and the stationary tests are on the same initial encoding. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Flag (stage count strobe epoch program input produced liveLong current Reads Contains)
open Queue.Binary (parse Move age)
open Queue.Flare.Focus.Path (live)
open Pulse (Word)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (n : Nat) (b : Bool)

theorem loaded : Queue.Binary.Loaded (sender n b) program := Flag.loaded _ _ _ _

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let t := strobe n b i
    let s := current n b i
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c Flag.shape (c.row t) d ↔ d=k) ∧
      t+k=strobe n b (i+1) ∧ Queue.Binary.State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (loaded n b) rfl l
  rw [show (Queue.Fast.raw program).length=18 by decide,
    show Queue.Fast.shape program=Flag.shape by decide] at z
  exact z

theorem firstWritten :
    let c := sender n false
    let j := stage n+3
    Contains c (c.row (strobe n false j)) ∧
    ∀i<j, ¬Contains c (c.row (strobe n false i)) := by
  have z : stage n+3≤count n := by unfold Flag.count Flag.pass;omega
  have h := advance n false _ (Flag.lives n false _ (Or.inr z))
  refine ⟨(Flag.decoded h.1).2.mp (Flag.firstGeneration n).1,?_⟩
  intro i l r
  have u := advance n false i (Flag.lives _ _ _ (Or.inr (by omega)))
  exact (Flag.firstGeneration n).2 i l ((Flag.decoded u.1).2.mpr r)

theorem firstRead :
    let c := sender n b
    let t := epoch n
    parse c 18 (c.row t) (count n) (produced n b)=true ∧
    (Reads c (c.row t) ↔ b=false) ∧
    ∀i<count n, ¬Reads c (c.row (strobe n b i)) := by
  have h := advance n b _ (Flag.lives n b (count n) (Or.inr (Nat.le_refl _)))
  dsimp only at h ⊢
  rw [Flag.common] at h
  have y : (current n b (count n)).tape=produced n b := by rw [Flag.generated];rfl
  refine ⟨by rw [←y];exact h.2.1,(Flag.decoded h.1).1.symm.trans ?_,?_⟩
  · cases b
    · exact iff_of_true (Flag.firstHead _) rfl
    exact iff_of_false (fun g => (liveLong _ _).2 (Flag.atFront g)) (by decide)
  intro i l r
  have v := advance n b i (Flag.lives _ _ _ (Or.inr (by omega)))
  exact (Flag.clear _ _ _ l).2 ((Flag.decoded v.1).1.mpr r)

theorem result :
    let x := encoding.row (input n b)
    let c := sender n b
    let s := CTS.initial program (input n b)
    let T := span (setup n)
    x (pin (setup n))=b ∧ run x T 31=b ∧
    ((∃t, report x t) ↔ Reads c (c.row (epoch n))) ∧
    ((∃t, report x t) ↔ Halts CTS.next Flag.detected s) ∧
    ((∃t, report x t) ↔ Halts CTS.next Flag.guarded s) ∧
    ((∃t, report x t) ↔ Halts CTS.next CTS.halted s) ∧
    ((∃t, word x t) ↔ Halts CTS.next CTS.halted s) := by
  obtain ⟨y,z⟩ := flagEvent (setup n) b (wide n)
  obtain ⟨e,h,l⟩ := Flag.outcome n b
  dsimp only
  rw [installed]
  exact ⟨Flag.initial ..,Flag.received ..,y.trans (firstRead n b).2.1.symm,
    y.trans h.symm,y.trans l.symm,y.trans e.symm,z.trans e.symm⟩

theorem signal :
    let x := encoding.row (input n false)
    let t := span (setup n)+976
    Onset (report x) t ∧ Onset (word x) t := by
  rw [installed]
  exact flagFirst _ (wide n)

theorem never (t : Nat) :
    let x := encoding.row (input n true)
    ¬report x t ∧ ¬word x t := by
  rw [installed]
  exact flagNever _ t

end Rule30.Coupler.Reed
