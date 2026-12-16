import Rule30.FlareTrackCoincideSparse
import Rule30.DoubleRelayBobbinTrackStrideFixed

/-! A sparse fixed-cadence command source suffices for the eleven-tick physical receiver. Delivery on one autonomous orbit remains an explicit hypothesis. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Strobe
variable {f : Nat → Option Nat}

def frame (d : Nat) (P w : Word) (x : Row) : Option Nat → Prop
  | none => left x d=false
  | some i =>
    (left x d=true ↔ High (boundary P w) (Stride.date P w i)) ∧
    (middle x d=true ↔ High (boundary P w) (Stride.date P w i+10)) ∧
    (right x d=true ↔ High (boundary P w) (Stride.date P w i+20))

/-- Copy three raw heads on every payload frame. Permit spacers and retries.
Each request number must appear. The schedule may ignore the fixed gaps
between the three requested command addresses and the next request. -/
def relay (x : Row) (d : Nat) (P w : Word) (f : Nat → Option Nat) :=
  Coincide.Armed x d ∧ (∀i,∃j,f j=some i) ∧
  ∀j,openAt x d j → frame d P w (run x (11*j)) (f j)

def channel (P w : Word) (f : Nat → Option Nat) (offset : Nat) (idle : Nat → Prop) (j : Nat) :=
  match f j with
  | some i => High (boundary P w) (Stride.date P w i + offset)
  | none => idle j

def a (P w : Word) (f : Nat → Option Nat) := channel P w f 0 (fun _ => False)
def b (x : Row) (d : Nat) (P w : Word) (f : Nat → Option Nat) :=
  channel P w f 10 (fun j => middle (run x (11*j)) d=true)
def c (x : Row) (d : Nat) (P w : Word) (f : Nat → Option Nat) :=
  channel P w f 20 (fun j => right (run x (11*j)) d=true)

theorem mounted (h : relay x d P w f) :
    connected x d (a P w f) (b x d P w f) (c x d P w f) := by
  refine ⟨h.1,?_,?_,?_⟩
  · intro j u
    have g := h.2.2 j u
    cases e : f j with
    | none => simp [e,frame] at g;simp [a,channel,e,g]
    | some i => rw [e,frame] at g;rw [a,channel,e];exact g.1
  · intro j u
    have g := h.2.2 j u
    cases e : f j with
    | none => rw [b,channel,e]
    | some i => rw [e,frame] at g;rw [b,channel,e];exact g.2.1
  intro j u
  have g := h.2.2 j u
  cases e : f j with
  | none => rw [c,channel,e]
  | some i => rw [e,frame] at g;rw [c,channel,e];exact g.2.2

theorem receipt :
    a P w f j ∧ b x d P w f j ∧ c x d P w f j ↔
    ∃i,f j=some i ∧ Triple (boundary P w) (Stride.date P w i) := by
  cases e : f j with
  | none => simp [a,channel,e]
  | some i => simp [a,b,c,channel,e,Triple,and_comm,and_left_comm,and_assoc]

theorem detected (g : Approaches P w) (t : 0<P.length) (h : relay x d P w f) :
    Column.detects x ↔ Weave.Stops (machine P).compile (false,w) := by
  rw [reports (mounted h),←Stride.sampled g t]
  constructor
  · rintro ⟨j,u⟩
    obtain ⟨i,_,v⟩ := receipt.mp u
    exact ⟨i,v⟩
  rintro ⟨i,v⟩
  obtain ⟨j,e⟩ := h.2.1 i
  exact ⟨j,receipt.mpr ⟨i,e,v⟩⟩

theorem atFirst (g : Approaches P w) (t : 1<P.length) (h : relay x d P w f)
    (z : Ends (boundary P w) (Stride.date P w r+30))
    (e : f j=some r) (s : ∀i<j,f i≠some r) :
    Column.initialPair x (11*j+247+286*d) ∧ Column.Heartbeat.breaks x (11*j+248+286*d) := by
  have v := (Stride.point g (by omega) r).mpr z
  refine timed (mounted h) ?_ (receipt.mpr ⟨r,e,v⟩)
  intro i l u
  obtain ⟨k,p,a⟩ := receipt.mp u
  rw [Stride.one t a v] at p
  exact s i l p

variable (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal (e : relay x d Fixed.P (Fixed.raw p s) f) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (detected (Fixed.approaches p s) (List.length_pos_iff.mpr Fixed.nonempty) e).trans
    (Fixed.correct p s)

theorem intact (e : relay x d Fixed.P (Fixed.raw p s) f) :
    Column.Heartbeat.intact x ↔ ¬Halts (Two.step p) (Two.stopped p) s := by
  rw [Column.Heartbeat.exact_clock e.1.west,←Column.equivalence e.1.west,universal p s e]

end Strobe

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
