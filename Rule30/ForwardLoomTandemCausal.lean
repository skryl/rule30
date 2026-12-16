import Rule30.ForwardLoomTandemVeto

namespace Rule30.ForwardLoom.Tandem
open Seam

theorem altered (b : Bool) (w : Word) :
    let X := atWrite b w
    let s := source (!b) true w
    packet (run X 1)=issued (after s (firstAge w)) ∧
    run X 120 1=b ∧ run X 120 2=false ∧
    packet (run X 121)=issued (after s (secondAge w (!b))) := by
  have g := contactBits (revised b) w
  dsimp only
  rw [(earlier b w).eq,atWrite,edit,(give _ _).eq,(triggered b w).eq,pairA,pairB]
  cases b <;> exact ⟨rfl,g.2.1,g.2.2.1,rfl⟩

theorem demonstration :
    firstGap (input true true []) 526 ∧
    ¬doubleLow (input false true []) ∧
    ¬doubleLow (atWrite true []) ∧ firstGap (atWrite false []) 121 ∧
    ¬doubleLow (atLeft []) ∧ ¬doubleLow (atRight []) := by
  have a : ¬Halts CTS.next marked (source false true []) := by
    rw [markedIff,show verdict false true []=none from rfl];simp
  have b : ¬Halts CTS.next marked (source true false []) := by
    rw [markedIff,show verdict true false []=none from rfl];simp
  have j := alert (s:=revised false) [] rfl
  exact ⟨atContact [],(neverInput (b:=false) (c:=true) (w:=[]) rfl).2,
    mt (reversed true []).mp a,Recall.Travel.loud (m:=0) (earlier false []) j.1,
    mt (both []).1.mp a,mt (both []).2.mp b⟩

end Rule30.ForwardLoom.Tandem
