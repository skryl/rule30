import Rule30.DoubleRelayBobbinTrackSuccession
import Rule30.DoubleRelayBobbinScriptSource

/-! A monitor on the FIFO pop stream. Ignore every low command
and remember only the last two residues of high commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096

variable {q : CTS.Program} {P w : Word}

private theorem clear (P : Word) (i : Nat) (l : 0<i) (u : i<10) :
    ¬High (Timing.warning P) i ∧ ¬High (closing P) i := by
  have t : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨fun h => Bool.false_ne_true (Option.some.inj (show some false=some true from h)),
    fun h => Bool.false_ne_true (Option.some.inj (show some false=some true from h))⟩

private theorem quiet {x y : CTS.Config q} {j : Nat}
    (e : iterateSource CTS.next x j=y) (d : ∀ i,0<i → i<10 → ¬High y i) :
    Adjacent x j (j+10) := by
  refine ⟨by omega,?_⟩
  intro k l u h
  rw [High,show k=j+(k-j) by omega,Code.plus,e] at h
  exact d (k-j) (by omega) (by omega) h

theorem sequence_of_warning {x : CTS.Config (Shape.table P)} {j : Nat}
    (e : iterateSource CTS.next x j=Timing.warning P) : Sequence246 x := by
  have d : iterateSource CTS.next x (j+10) = closing P := by rw [Code.plus,e,Timing.warn10];rfl
  have g : iterateSource CTS.next x (j+10+10) = pulse P := by
    rw [Code.plus,d,closing,Timing.singleton10];rfl
  refine ⟨j,j+10,j+10+10,?_,quiet e (fun i l t => (clear P i l t).1),?_,
    quiet d (fun i l t => (clear P i l t).2),?_⟩
  · rw [Pop,High,e];exact ⟨rfl,rfl⟩
  · rw [Pop,High,d];exact ⟨rfl,rfl⟩
  rw [Pop,High,g];exact ⟨rfl,rfl⟩

theorem Sequence246.triple (g : Sequence246 (boundary P w)) (h : P≠[]) :
    ∃i,Triple (boundary P w) i ∧ i%8=2 := by
  obtain ⟨i,j,k,a,b,d,e,f⟩ := g
  have t := Pop.ten h a b d
  have u := Pop.ten h d e f
  refine ⟨i,⟨a.1,?_,?_⟩,Pop.phase (q:=Shape.table P) (x:=Weave.input w) a⟩
  · exact t ▸ d.1
  rw [show i+20=k by omega]
  exact f.1

theorem Approaches.sequence (a : Approaches P w) (h : P≠[]) :
    Sequence246 (boundary P w) ↔ Weave.Stops (machine P).compile (false,w) := by
  have l := List.length_pos_iff.mpr h
  constructor
  · intro g
    obtain ⟨i,t,_⟩ := g.triple h
    exact Triple.sound l i t
  intro t
  obtain ⟨_,e⟩ := (a t).warning l
  exact sequence_of_warning e

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem Fixed.sequence :
    Sequence246 (CTS.initial Fixed.source (Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Fixed.approaches p s).sequence Fixed.nonempty).trans (Fixed.correct p s)

theorem Twin.Fixed.sequence :
    Sequence246 (CTS.initial Twin.Fixed.program (Twin.Fixed.seed p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Twin.approaches Universal.program (Universal.initial p s)).sequence
    Twin.Fixed.nonempty).trans (Twin.Fixed.correct p s)

end Rule30.DoubleRelay.Bobbin.Track

namespace Rule30.DoubleRelay.Bobbin.Script
open Track
set_option Elab.async false
variable {n : Nat} (p : Table n) (s : State n)

theorem approaches : Approaches payload (word p s) :=
  alphabet.approaches machine (Deck.nonempty program) (Deck.present (initial p s))
    (Deck.correct program (initial p s)).1

theorem signal :
    (∃j,Triple (CTS.initial source (input p s)) j) ↔ Halts (Two.step p) (Two.stopped p) s :=
  ((approaches p s).signal (alphabet.program_pos machine)).trans (fixed p s)

theorem sequence :
    Sequence246 (CTS.initial source (input p s)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  ((approaches p s).sequence (List.length_pos_iff.mp (alphabet.program_pos machine))).trans
    (fixed p s)

end Rule30.DoubleRelay.Bobbin.Script
