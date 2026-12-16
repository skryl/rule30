import Rule30.ForwardLoomTandemTag

namespace Rule30.ForwardLoom.Tandem
open Seam

theorem pairA (s : Trial) (w : Word) :
    packet (receipt s w)=issued (after (source s.older s.rightIn w) (firstAge w)) := by
  rw [fired,packet]
  have a := (firstReceipt s w).2.2.2.2.2
  rw [returned,List.cons.injEq,List.cons.injEq,List.cons.injEq,List.cons.injEq] at a
  rw [a.2.1,a.2.2.1,a.2.2.2.1,returned,a.1,a.2.1,a.2.2.1,a.2.2.2.1]
  cases s.older <;> rfl

theorem pairB (s : Trial) (w : Word) :
    packet (result s w)=issued (after (source s.b s.c w) (secondAge w s.b)) := by
  rw [content,issuedNext]

theorem writes (b c : Bool) (w : Word) :
    let X := input b c w
    let s := source b c w
    packet (run X 406)=issued (after s (firstAge w)) ∧
    packet (run X 526)=issued (after s (secondAge w b)) := by
  dsimp only
  rw [(emitted _ _ _).eq,(combined _ _ _).eq,pairA,pairB,
    show (trial b c).older=b by cases b <;> cases c <;> rfl,
    show (trial b c).rightIn=c by cases b <;> cases c <;> rfl,
    show (trial b c).b=b by cases b <;> cases c <;> rfl,
    show (trial b c).c=c by cases b <;> cases c <;> rfl]
  exact ⟨rfl,rfl⟩

theorem adjacent (b c : Bool) (w : Word) :
    let X := input b c w
    run X 405 2=b ∧ run X 525 1=(!b) ∧ run X 525 2=(!c) ∧
    run X 526 1=(b && c) ∧ run X 527 0=(!(b && c)) := by
  have g := firstReceipt (trial b c) w
  have h := contactBits (trial b c) w
  have k : run (input b c w) 527=run (result (trial b c) w) 1 := by
    rw [show 527=526+1 by rfl,run_add,(combined _ _ _).eq]
  dsimp only
  rw [(natural _ _ _).eq,(incomingB _ _ _).eq,(combined _ _ _).eq,k]
  cases b <;> cases c <;> exact ⟨g.2.2.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

end Rule30.ForwardLoom.Tandem
