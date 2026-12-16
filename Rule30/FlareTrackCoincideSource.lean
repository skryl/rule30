import Rule30.FlareTrackCoincideLink
import Rule30.DoubleRelayBobbinTrackThree

/-! Three raw command copies per eight commands suffice for the fixed universal source, conditionally on delivery. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

private theorem phase (z : CTS.Config q) (j : Nat)
    (g : ¬CTS.halted (iterateSource CTS.next z j)) :
    (iterateSource CTS.next z j).phase.val=(z.phase.val+j)%q.size := by
  induction j generalizing z with
  | zero => exact (Nat.mod_eq_of_lt z.phase.isLt).symm
  | succ j ih =>
    have h := ih (CTS.next z) g
    rw [iterateSource,h]
    cases e : z.tape with
    | nil =>
      exact False.elim (g (Timing.sticky e _))
    | cons b u =>
      rw [CTS.next,e]
      change ((z.phase.val+1)%q.size+j)%q.size=_
      rw [Nat.mod_add_mod]
      congr 1
      omega

theorem warningRank (e : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    j%8=2 := by
  have g : ¬CTS.halted (iterateSource CTS.next (boundary P w) j) := by
    rw [e];exact List.cons_ne_nil _ _
  have h := phase (boundary P w) j g
  rw [e] at h
  change 2=(0+j)%8 at h
  simpa using h.symm

/-- Only one triple per eight successive commands is needed. -/
theorem sampled (a : Approaches P w) (h : 0<P.length) :
    (∃i,Triple (boundary P w) (8*i+2)) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨i,b⟩;exact Triple.sound h _ b
  intro t
  obtain ⟨j,e⟩ := (a t).warning h
  have g := warningRank e
  exact ⟨j/8,by rw [show 8*(j/8)+2=j by omega];exact warn_triple e⟩

def copies (x : Row) (m : Nat) (z : CTS.Config q) :=
  connected x m (fun i => High z (8*i+2)) (fun i => High z (8*i+12)) (fun i => High z (8*i+22))

theorem copies_iff {z : CTS.Config q} (e : copies x d z) :
    Column.detects x ↔ ∃i,Triple z (8*i+2) := reports e

theorem transfer (a : Approaches P w) (h : 0<P.length)
    (e : copies x d (boundary P w)) :
    Column.detects x ↔ Weave.Stops (machine P).compile (false,w) :=
  (copies_iff e).trans (sampled a h)

variable (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem binary (e : copies x d (CTS.initial (Binary.source p) (Binary.input p s))) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (transfer (Binary.approaches p s) ((Weave.Counter.Small.symbols n).program_pos _) e).trans
    (Binary.correct p s)

theorem fixedTable (e : copies x d (CTS.initial Fixed.source (Fixed.input p s))) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (transfer (Fixed.approaches p s) (List.length_pos_iff.mpr Fixed.nonempty) e).trans
    (Fixed.correct p s)

theorem fixedTag (e : copies x d (CTS.initial Fixed.source (Fixed.input p s))) :
    Column.detects x ↔ Halts CTS.next CTS.halted (CTS.initial Fixed.source (Fixed.input p s)) :=
  (fixedTable p s e).trans (Fixed.correct p s).symm

theorem fixedClock (e : copies x d (CTS.initial Fixed.source (Fixed.input p s))) :
    Column.Heartbeat.intact x ↔ ¬Halts (Two.step p) (Two.stopped p) s := by
  have a : Coincide.Armed x d := e.1
  rw [Column.Heartbeat.exact_clock a.west,←Column.equivalence a.west,fixedTable p s e]

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
