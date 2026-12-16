import Rule30.ForwardLoomCycleLiveCorruption

namespace Rule30.ForwardLoom.Cycle.Live
open Seam

theorem opening : supply=Recall.pre [true,true] (ground 2) := (schedule 0 2).symm

theorem packetEdit {x : Nat} (h : low (home false) x) :
    let Y := run (state x) 14
    Strike (edit Y) 3 := by
  dsimp only
  rw [revisit,Cycle.hold,returnPath,combine]
  have r := reach false h
  rw [show 14=(hide++narrow++openUp).length from rfl,(r.1.done _).eq]
  change Strike (Recall.reverseAt (Recall.line (returnTo false) supply _) 1) _
  rw [opening,←combine]
  exact alert r.2 (by decide +kernel) (Cycle.next (rhythm _) (.pair true .ender)) rfl (by decide)

theorem remoteEdit {x : Nat} (h : low (home false) x) :
    let Y := run (state x) 12
    Strike (Recall.reverseAt Y 3) 4 := by
  obtain ⟨y,g,a⟩ := vacant h false supply
  dsimp only
  rw [revisit,Cycle.hold,a]
  change Strike (Recall.reverseAt (Recall.line openUp (Recall.pre (returnTo false) supply) y) 3) _
  rw [←combine,opening,←combine]
  exact alert g (by decide +kernel)
    (Cycle.next (Cycle.next (rhythm _) (rhythm _)) (.pair true .ender)) rfl (by decide)

theorem test {w : Word} (h : first false w=none) (k : Nat) :
    let X := run (Live.input w) (enters w+18*k)
    let Y := run X 14
    let Z := edit Y
    returned Y=loop ∧ returned Z=[false,false,true,true] ∧
    Strike Z 3 ∧ Strike (Recall.reverseAt (run X 12) 3) 4 ∧
    ¬doubleLow (Live.input w) := by
  have a := (writes h k).2.2.2.1
  have b : ∀Y : Row,returned Y=loop → returned (edit Y)=[false,false,true,true] := by
    intro Y g
    simp only [returned,loop,List.cons.injEq,and_true] at g
    change [Y 0,Y 1,!Y 2,Y 3]=_
    rw [g.1,g.2.1,g.2.2.1,g.2.2.2];rfl
  obtain ⟨y,m,e⟩ := late h k
  refine ⟨a,b _ a,?_,?_,(Live.never h).2.2.2⟩
  · dsimp only
    rw [e];exact packetEdit m
  dsimp only
  rw [e];exact remoteEdit m

end Rule30.ForwardLoom.Cycle.Live
