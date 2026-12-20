import Rule30.GridRevisitMajorityLookupRow

/-!
Each table row adds exactly two independent variable cells. The remaining operands are wired high. The address program's pins and both table lanes are disjoint.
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

def atPin (p : List Op) (m j : Nat) (l : j < (start p m).length) :=
  Script.pin (start p m) ⟨j,l⟩

def dataPin (p : List Op) (m j : Nat) (g : Bool) (h : j<m) :=
  atPin p m (p.length+4*j+g.toNat) (by
    rw [(sizes p m).1]; cases g <;> simp <;> omega)

theorem tablePin (p : List Op) (u d e : Input) (g : Bool) (h : j<m) :
    row p m u d e (dataPin p m j g h)=if g then e j else d j := by
  rw [row,dataPin,atPin,Script.valueAt]
  simp only [input]
  cases g <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [if_neg (by omega),if_pos (by omega),show (p.length+4*j+0-p.length)/4=j by omega]
    rfl
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (p.length+4*j+1-p.length)/4=j by omega]
  rfl

theorem separate (p : List Op) (a b : Bool) (h : j<m) (l : k<m) :
    dataPin p m j a h=dataPin p m k b l ↔ j=k ∧ a=b := by
  rw [dataPin,dataPin,atPin,atPin,Script.distinct,Fin.ext_iff]
  cases a <;> cases b <;> simp <;> omega

theorem initial (p : List Op) (m : Nat) (u d e : Input) (h : j<p.length) :
    row p m u d e (atPin p m j (by rw [(sizes p m).1];omega))=u j := by
  rw [row,atPin,Script.valueAt]
  exact if_pos h

theorem wiring (p : List Op) (m : Nat) (u d e : Input) (i : Int) :
    row p m u d e i=match Script.pick (start p m) 72 (↑(Script.center (start p m).length)-i).toNat with
      | some k => if i≤↑(Script.center (start p m).length) then input p u d e k
                  else row p m (fun _=>false) (fun _=>false) (fun _=>false) i
      | none => row p m (fun _=>false) (fun _=>false) (fun _=>false) i := by
  by_cases l : ∃j, i=Script.pin (start p m) j
  · obtain ⟨j,rfl⟩ := l
    rw [row,Script.valueAt,(Script.unique _ _ _ j.isLt).mpr (by unfold Script.pin;omega)]
    simp only [if_pos (Script.locate _ j).2]
  have z : row p m u d e i=row p m (fun _=>false) (fun _=>false) (fun _=>false) i :=
    Script.common _ _ _ _ (fun j eq=>l ⟨j,eq⟩)
  rw [z]
  split
  · rename_i k h
    split
    · have e := Script.range _ _ _ h
      have r := (Script.unique _ _ _ e).mp h
      exact (l ⟨⟨k,e⟩,by unfold Script.pin;simp only;omega⟩).elim
    rfl
  rfl

end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
