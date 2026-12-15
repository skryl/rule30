import Rule30.TwoRenewBinaryTick

/-!
A single physical edit of an already written bit reproduces the
opposite operand's numeric result and the whole detector schedule
for an arbitrary continuation. Nothing is reinstalled.
-/
namespace Rule30.Two.Renewal.Binary.Deck
open Feedback.Five Feedback Recurrent Control

variable {p : Deck} {c : Bool}

theorem Valid.revised (h : p.Valid c) (u : Word) (d : Bool) (v : Word) :
    p.post.Live (p.restored c (u++d::v) u.length)
      (Handoff.endTape (p.turn (u++d::v).length) p.post)
      (label (outcome c (patched u d v) c)) := by
  rw [←p.aligned]
  exact (h.active c (u++d::v)).handoff

theorem Valid.write (h : p.Valid c) (u : Word) (d : Bool) (v : Word) :
    let w := u++d::v
    let x := p.port c w
    run ((p.input c w).row []) (p.tick u.length) (p.site w.length u.length)=d ∧
    value x w.length=result (amount c w) c ∧
    newWord x u.length v.length=result (amount c (patched u d v)) c ∧
    ((!p.restored c w u.length 7)≠zero x w.length ↔
      c=true ∧ number u=0 ∧ number v=0) := by
  have a := h.active c (u++d::v)
  dsimp only
  rw [p.pin,←p.aligned]
  exact ⟨a.tap.2.2.1,a.read.2.1,a.written,a.sensitive⟩

theorem Valid.after (h : p.Valid c) (u : Word) (d : Bool) (v : Word) (t : Nat) :
    detector.fires (run (p.edited c (u++d::v) u.length) t) ↔
      p.tick u.length+t=p.date (u++d::v).length ∧
      p.post.action (label (outcome c (patched u d v) c))=0 := by
  let w := u++d::v
  have e : p.tick u.length≤13*p.turn w.length := by
    unfold tick turn turnAt w
    rw [List.length_append,List.length_cons];omega
  have b : ∀ j< -(p.tick u.length:Int), p.cut c w u.length j=run (p.seed c w) (p.tick u.length) j := by
    intro j hj
    unfold tick at hj
    rw [cut,toggle,if_neg (by unfold offset;omega)]
  rw [p.shift]
  exact Handoff.resumed (Handoff.guarded (h.end_live c w)) e b (h.revised u d v) t

theorem Valid.replay (h : p.Valid c) (u : Word) (d : Bool) (v : Word) (t : Nat) :
    detector.fires (run (p.edited c (u++d::v) u.length) t) ↔
      detector.fires (run ((p.input c (patched u d v)).row []) (p.tick u.length+t)) := by
  rw [h.after,h.report,show (patched u d v).length=(u++d::v).length by
    simp only [patched,List.length_append,List.length_cons]]

end Rule30.Two.Renewal.Binary.Deck
