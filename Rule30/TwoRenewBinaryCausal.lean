import Rule30.TwoRenewBinaryPair

/-!
One actual written digit, two complete legal X operations.
Both signs and all higher bits are produced by the same installation.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control
open Sign (Query)

variable (q : Query) (x : Operand) (u : Word) (d : Bool) (v : Word)
  {c : Bool} (e : (!q.accept)=c)

include e

theorem alternate :
    let p := deck q x
    let w := u++d::v
    let r := rerouted p c w u.length
    Reads x r (select c c (patched u d v)) := by
  have h := valid_pair q x
  rw [e] at h
  exact second (h.revised u d v)

theorem difference :
    let p := deck q x
    let w := u++d::v
    let a := bank p c w
    let b := rerouted p c w u.length
    before b x.high.length=before a x.high.length ∧
    (value b x.high.length≠value a x.high.length ↔
      c=true ∧ number u=0 ∧ number v=0) := by
  dsimp only
  have h := valid_pair q x
  rw [e] at h
  have f : Reads x (bank (deck q x) c (u++d::v)) (select c c (u++d::v)) :=
    second (h.end_live c (u++d::v))
  obtain ⟨a,b⟩ := Reads.change (alternate q x u d v e) f
  have r := h.active c (u++d::v)
  have s := r.sensitive
  rw [r.newZero,r.written,r.probe.1] at s
  exact ⟨a,b.trans s⟩

theorem directed (t : Nat) :
    let p := deck q x
    let w := u++d::v
    detector.fires (run (p.edited c w u.length) t) ↔
      p.tick u.length+t=p.date w.length ∧
      select c c (patched u d v)=true ∧ x.num≤1 := by
  have h := valid_pair q x
  rw [e] at h
  dsimp only
  rw [h.after,show (deck q x).post=follow x from rfl,follows]

theorem sensitivity :
    let p := deck q x
    let w := u++d::v
    let a := (p.input c w).row []
    let b := p.edited c w u.length
    (¬(detector.eventually a ↔ detector.eventually b)) ↔
      c=true ∧ number u=0 ∧ number v=0 ∧ x.num≤1 := by
  dsimp only
  have h := valid_pair q x
  rw [e] at h
  have r := h.active c (u++d::v)
  have s := r.sensitive
  rw [r.newZero,r.written,r.probe.1] at s
  have l : (deck q x).tick u.length≤(deck q x).date (u++d::v).length := by
    unfold Deck.tick Deck.date Deck.turnAt Handoff.date Handoff.span Deck.turn
    rw [List.length_append,List.length_cons];omega
  have a : ∃ t, (deck q x).tick u.length+t=(deck q x).date (u++d::v).length :=
    ⟨_,Nat.add_sub_of_le l⟩
  simp only [Detector.eventually,h.report,directed q x u d v e,
    show (deck q x).post=follow x from rfl,follows,exists_eq_left,
    exists_and_right,a,true_and]
  change select c c (patched u d v)≠select c c (u++d::v) ↔ _ at s
  have z : (select c c (patched u d v)≠select c c (u++d::v) ∧ x.num≤1) ↔
      c=true ∧ number u=0 ∧ number v=0 ∧ x.num≤1 := by rw [s,and_assoc,and_assoc]
  rw [←z]
  cases select c c (patched u d v) <;> cases select c c (u++d::v) <;> simp

end Rule30.Two.Renewal.Binary
