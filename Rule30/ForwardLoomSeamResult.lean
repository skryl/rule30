import Rule30.ForwardLoomSeamClock

/-! The first simultaneous report and packet, the missed beat, and
the unphased single-column report are equivalent halt predicates.
Every live run reaches a cycle whose active high digit is necessary. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

theorem witness {w : Word} {i : Nat} (h : first false w=some i) :
    i≤w.length ∧ First (start w) (whereAt w i) ∧ Sent (code.row w) (date i) ∧
      flag (run (code.row w) (date i))=issued (after (start w) (whereAt w i)) ∧
      Missing (code.row w) (10*i+10) ∧ firstGap (code.row w) (date i) := by
  rw [installed]
  obtain ⟨u,f⟩ := firstMark h
  exact ⟨u,f,report h,(report h).2.trans f.1.symm,off h⟩

theorem oscillator (w : Word) :
    (Halts CTS.next marked (start w) ↔ broken (code.row w)) ∧
      (Halts CTS.next marked (start w) ↔ doubleLow (code.row w)) := by
  rw [installed,source]
  cases e : first false w with
  | none =>
    obtain ⟨a,b⟩ := on e
    have t : ¬broken (seed w) := by
      rintro ⟨j,r⟩
      exact Bool.false_ne_true (r.symm.trans (a j))
    simp [b,t]
  | some i =>
    have t := off e
    exact ⟨⟨fun _ => ⟨_,t.1.1⟩,fun _ => ⟨_,rfl⟩⟩,
      ⟨fun _ => ⟨_,t.2.1⟩,fun _ => ⟨_,rfl⟩⟩⟩

def endAt (w : Word) := steps w+(count w w.length+2)

theorem active_tail {w : Word} (h : first false w=none) :
    Safe (start w) ∧ (∀j,beat (code.row w) j=true) ∧
      ∃n,∀k,
        let u := after (start w) (endAt w+4*k)
        let z := run (code.row w) (total w+10*k)
        u=repeatAt n ∧ issued (after u 3)=loop ∧
          returned z=loop ∧ returned (run z 10)=loop ∧
          returned (run (flip z) 10)=lost := by
  rw [installed]
  obtain ⟨n,p⟩ := persists h
  refine ⟨noMark h,(on h).1,n,fun k => ?_⟩
  dsimp only
  rw [endAt,combine,p.same,(tail_command n k).1]
  have a := controls h k
  exact ⟨rfl,(repeats n).2,a.1,a.2.1,a.2.2.1⟩

end Rule30.ForwardLoom.Seam
