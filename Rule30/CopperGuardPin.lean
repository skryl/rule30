import Rule30.PentaChorusDates
import Rule30.CenterEdge
/-! A Pin requires 011011110 immediately before the data bit and
a stretch of Flare background. We ask how far west that stretch can
extend at a later contact. All east continuations are free. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


def template (j : Int) : Bool :=
  if j<0 then bit (83+j) else (246 : Nat).testBit j.toNat

/-- A finite strip. The raw input at A is unrestricted. -/
def Strip (x : Row) (s A : Int) :=
  s≤A-9 ∧ ∀i : Int,s≤i → i<A → x i=template (i-(A-9))

variable {x : Row} {s A : Int}

theorem full (h : Pin.Port x A) (v : s≤A-9) : Strip x s A := by
  refine ⟨v,?_⟩
  intro i _ l
  rw [template]
  split
  · exact h.1 i (by omega)
  rw [←h.2,word_bit _ _ (by omega),show A-9+↑(i-(A-9)).toNat=i by omega]

theorem pure {b p : Int} (h : Base x b p) (g : Strip x s A)
    (l : A≤b) : False := by
  have z : ∀i : Fin 143,¬∀j : Fin 9, bit (↑i.val+↑j.val)=template ↑j.val := by decide +kernel
  let q : Fin 143 := ⟨((p+(A-9-b))%143).toNat,by omega⟩
  apply z q
  intro j
  have y := g.2 (A-9+↑j.val) (by have := g.1;omega) (by omega)
  rw [h _ (by omega),show A-9+↑j.val-(A-9)=↑j.val by omega] at y
  exact (same (by dsimp [q];omega)).trans y

end Rule30.Copper.GuardPin
