import Rule30.GridRevisitVisitThreeSignalCheck

/-!
The exact local instruction boundary. This 20-site literal is disjoint from the three writable operands. It fires every 98,304 ticks including the initial row, with no stray occurrence.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Three
open Ruler (frame)

def fires (x : Row) := Flag (fun r => x (-↑r))

variable {x : Row} {m k : Nat}

theorem fields (k : Nat) (j : Nat) (l : j<20) : (word k).testBit (13+j)=mark.testBit j := by
  have w : ∀v : Fin 8, ∀j : Fin 20,(word v).testBit (13+j.val)=mark.testBit j.val := by
    decide +kernel
  rw [←modWord]
  exact w ⟨k%8,by omega⟩ ⟨j,l⟩

theorem Ready.fires (h : Ready x m k) : Three.fires x := by
  intro j l
  exact (h.field (13+j) (by omega)).trans (fields _ _ l)

theorem Ready.exact (h : Ready x m k) (t : Nat) :
    Three.fires (frame x t) ↔ t%98304=0 := by
  constructor
  · intro f
    let u := k+7*m
    have e := Ruler.same (fitsAny h) t
    rw [←Ruler.add] at e
    have q : Flag (Dispatch.strip (8192*u) (start m+t)) := by
      intro j l
      have v := e (-↑(13+j:Nat)) (by omega)
      rw [Ruler.frame,Ruler.frame,
        show -↑(13+j:Nat)+↑(start m+t:Nat)=(↑(start m+t:Nat):Int)-↑(13+j:Nat) by omega] at v
      exact v.symm.trans (f _ l)
    have w := only _ _ q
    unfold start at w
    omega
  intro l
  rw [show t=98304*(t/98304) by omega]
  exact (h.cycles _).fires

theorem signal (k t : Nat) : fires (frame (deck k) t) ↔ t%98304=0 :=
  (loaded k).exact t

end Three

end Rule30.Grid.Revisit.Visit
