import Rule30.ForwardLoomCycleLiveVisit

/-! Every actual circulating issue on the unmarked tag branch has
a literal stationary packet on the same uninterrupted Rule 30 run. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam Watched

theorem writes {w : Word} (h : first false w=none) (k : Nat) :
    let X := run (Live.input w) (enters w+18*k)
    let Y := run X 14
    let s := after (start w) (endAt w+4*k)
    s=repeatAt (tally w) ∧ s.tape.take 4=loop ∧
    Tour X false ∧ returned Y=loop ∧ output Y=issued (after s 3) := by
  obtain ⟨y,m,e⟩ := late h k
  dsimp only
  rw [e,Seam.combine,(admit h).returns.same,(tail_command _ k).1,(repeats _).2]
  have d := issuedAt m 0
  rw [show 18*0+14=14 by decide] at d
  refine ⟨rfl,?_,?_,d.1,d.2.1⟩
  · rw [repeatAt,Seam.expose];rfl
  rw [revisit];exact tour m false supply

theorem markedAt {w : Word} {i : Nat} (h : first false w=some i) :
    Seam.First (start w) (whereAt w i) ∧
    Sent (Live.input w) (Cycle.date i) ∧ Missing (Live.input w) (27*i+11) ∧
    firstGap (Live.input w) (Cycle.date i) := by
  have g := Live.answer w
  rw [h,Answer] at g
  rw [Cycle.date,show 54*i+22=2*(27*i+11) by omega]
  exact ⟨(firstMark h).2,g.packet,g.missed,g.first⟩

theorem never {w : Word} (h : first false w=none) :
    Seam.Safe (start w) ∧ ¬alarm.eventually (Live.input w) ∧
    (∀j,beat (Live.input w) j=true) ∧ ¬doubleLow (Live.input w) := by
  have g := Live.answer w
  rw [h,Answer] at g
  exact ⟨noMark h,g.silent,g.high,g.intact⟩

theorem exact (w : Word) :
    (doubleLow (Live.input w) ↔ Halts CTS.next marked (start w)) ∧
    (alarm.eventually (Live.input w) ↔ Halts CTS.next marked (start w)) ∧
    (broken (Live.input w) ↔ Halts CTS.next marked (start w)) := by
  rw [source]
  cases h : first false w with
  | none =>
    obtain ⟨_,a,b,c⟩ := Live.never h
    have d : ¬broken (Live.input w) := by
      rintro ⟨j,g⟩
      exact Bool.false_ne_true (g.symm.trans (b j))
    simp [a,c,d]
  | some i =>
    obtain ⟨_,a,b,c⟩ := Live.markedAt h
    have v : doubleLow (Live.input w) := ⟨_,c.1⟩
    have l : alarm.eventually (Live.input w) := ⟨_,a.1.1⟩
    have f : broken (Live.input w) := ⟨_,b.1⟩
    simp [v,l,f]

end Rule30.ForwardLoom.Cycle.Live
