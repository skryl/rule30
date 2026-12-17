import Rule30.PentaTollEastStrikeGridFifoCadenceClip

/-! An input-independent, one-site path and one fixed finite-recording
algorithm. Every report certifies a source halt. After a halt all
sufficiently long recordings from the start report. No fixed bound is
placed on recording length, arithmetic, or computation in the reader. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Overlay (parse start)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def recording := trace (machine p s).x

theorem opening (i : Nat) (l : i<(Overlay.start p s).length) :
    recording p s (3*i)=(Overlay.start p s)[i] := by
  dsimp only [recording,machine,Overlay.packedBoard,field]
  exact sample Track.Latch.Fixed.P (word p s) (Overlay.start p s) i l

theorem first :
    parse 0 (digits (recording p s) (Overlay.start p s).length)=some (Universal.number p s) := by
  have h : digits (recording p s) (Overlay.start p s).length=Overlay.start p s := by
    unfold digits
    apply List.ext_getElem
    · rw [List.length_ofFn]
    intro i _ l
    rw [List.getElem_ofFn]
    exact opening p s i l
  rw [h]
  simpa only [List.append_nil] using Overlay.recovered (Universal.number p s) []

theorem startup {t z : Nat} (h : load (clip (recording p s) t)=some z) :
    z=Universal.number p s := by
  rw [init] at h
  rcases Nat.le_total (t/3) (Overlay.start p s).length with l|l
  · exact Option.some.inj ((extend h (longer _ l)).symm.trans (first p s))
  exact Option.some.inj (h.symm.trans (extend (first p s) (longer _ l)))

theorem acquire (t : Nat) (h : 3*(Overlay.start p s).length≤t) :
    load (clip (recording p s) t)=some (Universal.number p s) := by
  rw [init]
  exact extend (first p s) (longer _ (by omega))

theorem observedPair (i : Nat) :
    (fromNumber (Universal.number p s)).accepts (recording p s) i=true ↔
    Quarter.high (machine p s) i := by
  rw [installed]
  exact accepts _ _

theorem head (i : Nat) :
    (fromNumber (Universal.number p s)).bit (recording p s) i 1=
      (TrackTriplet.rest Track.Latch.Fixed.P (word p s) i).headD false := by
  rw [installed,recording,measured]
  exact Quarter.reads _ (Track.Latch.Fixed.correct p s) i

theorem command (i : Nat) :
    (fromNumber (Universal.number p s)).accepts (recording p s) i=true ↔
    iterateSource CTS.next (Track.Latch.initial Track.Latch.Fixed.P (word p s)) i=
      Track.Latch.seed Track.Latch.Fixed.P :=
  (observedPair p s i).trans (Quarter.terminal _ (Track.Latch.Fixed.correct p s) i)

theorem sound (t : Nat) (h : report (clip (recording p s) t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨z,e,i,b⟩ := observed _ _ h
  rw [startup p s e,observedPair] at b
  exact Quarter.sound _ (Track.Latch.Fixed.correct p s) b

theorem persistent (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → report (clip (recording p s) t)=true := by
  obtain ⟨i,_,a⟩ := (Quarter.detection (machine p s) (Track.Latch.Fixed.correct p s) 0).mpr h
  obtain ⟨m,g⟩ := complete _ _ _ ((observedPair _ _ i).mpr a)
  refine ⟨m+3*(Overlay.start p s).length,?_⟩
  intro t l
  rw [report,acquire _ _ _ (by omega),List.any_eq_true]
  obtain ⟨b,e⟩ := g t (by omega)
  exact ⟨i,List.mem_range.mpr (by rw [clipLength];exact b),e⟩

theorem detects (cut : Nat) :
    (∃t,cut≤t ∧ report (clip (recording p s) t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,_,b⟩
    exact sound p s t b
  intro h
  obtain ⟨m,g⟩ := persistent p s h
  exact ⟨m+cut,by omega,g _ (by omega)⟩

theorem combined (cut : Nat) :
    let x := (machine p s).x
    ((∃t,cut≤t ∧ report (clip (fun k => run x k (site k)) t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run x t)) ↔
      ∃k,k%14=5 ∧ pickup x k=true) := by
  refine ⟨detects p s cut,?_⟩
  dsimp only [machine,Overlay.packedBoard]
  exact Overlay.receiver _ _ _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
