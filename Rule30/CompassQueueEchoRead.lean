import Rule30.CompassQueueEchoStamps

/-!
Compare the first return with the second. If the first wins, the
head is 1. Otherwise compare the second with the fourth. If the
second wins the head is 0. In the remaining case the queue is empty.
For both nonempty outcomes the winning row is the surviving launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program)
open Pulse (Word)

def Read (L : Trace) (s : Nat) (b : Option Bool) (z : Stamps) : Prop :=
  Contacts L s z ∧
  match b with
  | some true => compareAt L z.two z.one true
  | some false => compareAt L z.two z.one false ∧ compareAt L z.four z.two true
  | none => compareAt L z.two z.one false ∧ compareAt L z.four z.two false

def Stamps.win (z : Stamps) (b : Bool) := if b then z.one else z.two

variable {L : Trace} {s j : Nat} {z z' : Stamps} {b c : Option Bool}

theorem Read.unique (h : Read L s b z) (g : Read L s c z') : b=c ∧ z=z' := by
  obtain rfl := h.1.unique g.1
  refine ⟨?_,rfl⟩
  have a := h.2
  have d := g.2
  rcases b with _|(_|_) <;> rcases c with _|(_|_) <;> simp only at a d <;>
    first | rfl
          | (have := Scan.unique a.1 d;contradiction)
          | (have := Scan.unique a d.1;contradiction)
          | (have := Scan.unique a.2 d.2;contradiction)

variable {p : Program} {w : Word} {u : Bool}

theorem Launch.read (h : Launch p L s j w) : Read L s w.head? (expected s j) := by
  refine ⟨h.contacts,?_⟩
  cases w with
  | nil =>
    have a := h.level (m:=1) (d:=1) (k:=0) (by decide)
    have d := h.level (m:=3) (d:=2) (k:=0) (by decide)
    have e := h.level (m:=7) (d:=3) (k:=0) (by decide)
    have v := order d a
    have w := order e d
    rw [decide_eq_false (by omega)] at v w
    exact ⟨v,w⟩
  | cons b w =>
    have eq := twice w
    cases b with
    | false =>
      have a := h.level (m:=1) (d:=1) (k:=2*body w+1) (by simp [body,Bool.toNat];omega)
      have d := h.level (m:=3) (d:=3) (k:=body w/2) (by simp [body,Bool.toNat];omega)
      have e := h.level (m:=7) (d:=2) (k:=body w+1) (by simp [body,Bool.toNat];omega)
      have v := order d a
      have z := order e d
      rw [decide_eq_false (by omega)] at v
      rw [decide_eq_true (by omega)] at z
      exact ⟨v,z⟩
    | true =>
      have a := h.level (m:=1) (d:=3) (k:=body w/2) (by simp [body,Bool.toNat];omega)
      have d := h.level (m:=3) (d:=1) (k:=2*body w+2) (by simp [body,Bool.toNat];omega)
      have v := order d a
      rw [decide_eq_true (by omega)] at v
      exact v

theorem Launch.exact (h : Launch p L s j w) :
    Read L s b z ↔ b=w.head? ∧ z=expected s j := by
  refine ⟨fun g => g.unique h.read,?_⟩
  rintro ⟨rfl,rfl⟩
  exact h.read

theorem chosen (u : Bool) (s j : Nat) :
    (expected s j).win u=s+skip j u := by
  cases u <;> simp [expected,Stamps.win,skip,Nat.pow_succ] <;> omega

theorem Launch.survivor (h : Launch p L s j (u::w)) :
    Launch p L ((expected s j).win u) (j+3) w := by
  rw [chosen]
  exact h.move (pop j u w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
