import Rule30.FlareTrackCoincideSource

/-! Variable spacing for raw command delivery. A spacer needs just one silent pin. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

/-- Each live slot carries three command bits. A spacer only asks for
the earliest pin to be low. No test on the other two pins. -/
def fits (m : Nat) (z : CTS.Config q) (y : Row) : Option Nat → Prop
  | none => left y m=false
  | some i =>
    (left y m=true ↔ High z (8*i+22)) ∧
    (middle y m=true ↔ High z (8*i+12)) ∧
    (right y m=true ↔ High z (8*i+2))

def delivery (x : Row) (m : Nat) (z : CTS.Config q) (f : Nat → Option Nat) :=
  Coincide.Armed x m ∧ (∀ i,∃j,f j=some i) ∧
  ∀j,openAt x m j → fits m z (run x (11*j)) (f j)

private def pick (p : Nat → Prop) (fallback : Prop) : Option Nat → Prop
  | none => fallback
  | some i => p i

theorem delivered {z : CTS.Config q} {f : Nat → Option Nat} (e : delivery x d z f) :
    Column.detects x ↔ ∃i,Triple z (8*i+2) := by
  let a (j : Nat) := pick (fun i => High z (8*i+22)) False (f j)
  let b (j : Nat) := pick (fun i => High z (8*i+12)) (middle (run x (11*j)) d=true) (f j)
  let c (j : Nat) := pick (fun i => High z (8*i+2)) (right (run x (11*j)) d=true) (f j)
  have h : connected x d a b c := by
    refine ⟨e.1,?_,?_,?_⟩
    · intro j u
      have v := e.2.2 j u
      unfold a
      cases h : f j with
      | none => rw [h,fits] at v;rw [pick,v];simp
      | some i => rw [h,fits] at v;exact v.1
    · intro j u
      have v := e.2.2 j u
      unfold b
      cases h : f j with
      | none => exact Iff.rfl
      | some i => rw [h,fits] at v;exact v.2.1
    intro j u
    have v := e.2.2 j u
    unfold c
    cases h : f j with
    | none => exact Iff.rfl
    | some i => rw [h,fits] at v;exact v.2.2
  rw [reports h]
  constructor
  · rintro ⟨j,u,v,w⟩
    unfold a at u
    unfold b at v
    unfold c at w
    cases g : f j with
    | none => rw [g,pick] at u;contradiction
    | some i =>
      rw [g,pick] at u v w
      exact ⟨i,w,v,u⟩
  rintro ⟨i,u,v,w⟩
  obtain ⟨j,g⟩ := e.2.1 i
  refine ⟨j,?_⟩
  unfold a b c
  rw [g]
  exact ⟨w,v,u⟩

variable {f : Nat → Option Nat}

theorem sparse (a : Approaches P w) (h : 0<P.length)
    (e : delivery x d (boundary P w) f) :
    Column.detects x ↔ Weave.Stops (machine P).compile (false,w) :=
  (delivered e).trans (sampled a h)

variable (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universalTable (e : delivery x d (CTS.initial Fixed.source (Fixed.input p s)) f) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (sparse (Fixed.approaches p s) (List.length_pos_iff.mpr Fixed.nonempty) e).trans
    (Fixed.correct p s)

theorem universalClock (e : delivery x d (CTS.initial Fixed.source (Fixed.input p s)) f) :
    Column.Heartbeat.intact x ↔ ¬Halts (Two.step p) (Two.stopped p) s := by
  rw [Column.Heartbeat.exact_clock e.1.west,←Column.equivalence e.1.west,universalTable p s e]

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
