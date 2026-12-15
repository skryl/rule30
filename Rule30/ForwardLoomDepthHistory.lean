import Rule30.ForwardLoomDepthNeighbor

/-! The physical comparison records the progress of the literal
U/D script, including the invisible D/E branch at its internal turn.
Depth.result and intervention classify both off-tie outcomes. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Balance (Station record footer Pulse)
open Duel (terms)
open Record (part)

variable (m n : Nat) (b : Bool)

theorem history (u v : Bits) (h : terms m n=u++v) :
    let s := station m n
    let z := s.answer (entry m n b)
    Pulse (run (start m n b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) z) (ForwardLoom.Weave.value (ForwardLoom.Balance.scan u) z) := by
  let s := station m n
  have a : s.work=part u++(ForwardLoom.Balance.scan v++footer (u++v)) := by
    change record (terms m n)=_
    rw [h]
    simp [record,part,ForwardLoom.Balance.scan,List.flatMap_append,List.append_assoc]
  exact s.history (entry m n b) _ _ a

theorem exposedSite :
    (clock m n b).tap (address (middle m n)+1)+↑(ticks (size m n))=site (size m n) ∧
    run (code.row (raw m n b)) (ticks (size m n)) (site (size m n))=
      (clock m n b).row (age (middle m n)) ((clock m n b).tap (address (middle m n)+1)) := by
  have g := (contact m n b).2
  rw [(geometry m n).1,(geometry m n).2.1,(contact m n b).1] at g
  rw [encoded]
  exact ⟨g.1,g.2.1⟩

theorem unbounded (d : Nat) :
    ∃ k,rounds k=d ∧ core k=0 ∧
      ((∀ u,ForwardLoom.Scale.detector.fires (run (start k k b) u) ↔
        u=decision (size k k)+612 ∧ b=true) ∧
       (ForwardLoom.Scale.detector.eventually (edit k k b) ↔ b=false)) := by
  obtain ⟨a,c⟩ := arbitrary d
  exact ⟨2^d-1,a,c,returnTime _ _,by rw [intervention];simp⟩

end Rule30.SparseTag.Depth
