import Rule30.BobbinHingeBank
import Rule30.BobbinHingeDivider
import Rule30.BobbinHingeOne

/-! The three ordinary decoder reads have only fixed leading residue. On the fourth read an arbitrary word is inserted between a fixed prefix and the residue of the other three banks. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def stream (s : Lane → Tape) (v : Tape) := block v++program s

theorem paths (z : Case) : act (digits z) (inlet z)=outlet z := by
  cases z
  · exact zeroPath
  · exact onePath
  · exact rise
  exact fallPath

private theorem arrived (z : Case) {u w : Tape} (h : Holds (outlet z) u w) :
    turns ⟨4,digits z++u⟩ (inlet z).length=⟨last z,left z++w⟩ := by
  have f : (4 : Digit)::act u (outlet z)=inlet z++[last z] := by
    rw [h.1]
    cases z <;> rfl
  have e := Fifo.Scale.joined (paths z) f
  rw [h.2] at e
  exact e

def remnant (i : Lane) := left (lane i)++(carry (lane i)++tail (lane i))
def front := left .down++carry .down
def back (s : Lane → Tape) := tail .down++below (program s) (outlet .down)

theorem enters (i : Lane) (s : Lane → Tape) (v : Tape) :
    turns ⟨4,digits (lane i)++stream s v⟩ 8=⟨last (lane i),remnant i++s i⟩ := by
  have h := (channel (lane i) v).append (original i s)
  have a : ∀k : Lane,lane k≠.down ∧ (inlet (lane k)).length=8 := by decide
  rw [if_neg (a i).1,List.append_nil] at h
  have e := arrived (lane i) h
  rw [(a i).2] at e
  rw [stream,remnant,List.append_assoc (left (lane i)) _ (s i)]
  exact e

theorem fourthEntry (s : Lane → Tape) (v : Tape) :
    turns ⟨4,digits .down++stream s v⟩ 6=⟨last .down,front++v++back s⟩ := by
  have h := (channel .down v).append (show Holds (outlet .down) (program s)
    (below (program s) (outlet .down)) from ⟨remaining s,rfl⟩)
  rw [if_pos rfl] at h
  have e := arrived .down h
  rw [show (inlet .down).length=6 from rfl] at e
  have a (p q r t u : Tape) : p++(q++r++t++u)=p++q++r++(t++u) := by
    simp only [List.append_assoc]
  rw [a (left .down) (carry .down) v (tail .down)] at e
  rw [front,back,stream]
  exact e


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
