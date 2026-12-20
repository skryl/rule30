import Rule30.GridRevisitMajorityTreeCopies
import Rule30.GridRevisitMajorityScriptPins

/-!
Every initial cell is either constant over the inputs or exactly one unmodified literal at a predetermined position.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

abbrev Slot (t : List Nat) := Fin (ops (compile t 0)).length

def pin (t : List Nat) (i : Slot t) :=
  Script.pin (ops (compile t 0)) i - origin (size t) (lead t)

def link (t : List Nat) (i : Slot t) := sourceWire (compile t 0) i

theorem distinct (t : List Nat) (i j : Slot t) : pin t i=pin t j ↔ i=j := by
  have h := Script.distinct (ops (compile t 0)) i j
  unfold pin
  exact ⟨fun y=>h.mp (by omega),by intro e;rw [e]⟩

theorem rawPin (t : List Nat) (u : Input) (i : Slot t) :
    board t u (pin t i)=(link t i).read u := by
  rw [board,layout,pin,HiddenTile.Fir.view,length,
      show origin (size t) (lead t) + (Script.pin (ops (compile t 0)) i - origin (size t) (lead t))=
          Script.pin (ops (compile t 0)) i by omega,
      Script.valueAt]
  rfl

theorem common (t : List Nat) (u v : Input) (p : Int)
    (h : ∀i,p≠pin t i) : board t u p=board t v p := by
  rw [board,board,layout,layout,HiddenTile.Fir.view,HiddenTile.Fir.view,length]
  apply Script.common
  intro i
  have r := h i
  unfold pin at r
  omega

theorem identifies (l : Program) (j : Nat) :
    0<copies l j ↔ ∃i, i<l.length ∧ sourceWire l i=.pin j := by
  rw [copies,List.count_pos_iff,List.mem_map]
  constructor
  · rintro ⟨⟨o,f⟩,p,q⟩
    obtain ⟨i,h⟩ := List.mem_iff_get.mp p
    refine ⟨i,i.isLt,?_⟩
    rw [sourceWire,List.getElem?_eq_getElem i.isLt,show l[i.val]=(o,f) from h]
    exact q
  · rintro ⟨i,h,q⟩
    refine ⟨l[i],List.getElem_mem h,?_⟩
    rw [sourceWire,List.getElem?_eq_getElem h] at q
    exact q

theorem captures (t : List Nat) (j : Nat) :
    j<inputs t ↔ ∃i, link t i=.pin j := by
  have q := coverage t 0 j
  constructor
  · intro h
    rw [if_pos (by omega)] at q
    obtain ⟨i,e,w⟩ := (identifies _ _).mp q.1
    exact ⟨⟨i,by rw [opLength];exact e⟩,w⟩
  · rintro ⟨i,e⟩
    have h := Nat.lt_of_lt_of_eq i.isLt (opLength (compile t 0))
    have y := (identifies (compile t 0) j).mpr ⟨i,h,e⟩
    split at q <;> omega

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
