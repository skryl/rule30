import Rule30.PentaKeelMovie
import Rule30.PentaKeelMatch

/-! One change at the shared generated read exchanges the two
entire subsequent observation sequences. No restart of the date,
table, tape or physical controls occurs during the experiment. -/
namespace Rule30.Penta.Keel.Match
open Penta.Match (input halts live)
open HiddenTile.Ivy.Fifo (line)
open Sail (panel)
set_option Elab.async false

local notation "P" => Penta.Match.program

def row (b : Bool) := strip.row (input b)
def trial (b : Bool) := edited (row b) strobe
def runOn (b : Bool) := follow P (trial b) strobe

theorem other (b : Bool) : invert (input b)=input (!b) := by cases b <;> rfl

theorem geometry (b : Bool) :
    edge (input b).length= -27 ∧ ready (input b).length=62 := by
  have v : beginRay (5+1)=25 := (beginRay.eq_2 5).trans dist
  rw [show (input b).length=2 by rfl,edge,ready,count,show rank 2=5 by rfl,v]
  exact ⟨tap,rfl⟩

theorem single (b : Bool) : row (!b)=change (row b) (-27) := by
  rw [row,row,←other,pairStrip (by simp [input]),(geometry b).1]

theorem address (b : Bool) : site strobe=edge (input b).length+↑(32*strobe) := by
  have h := oneRay P (input b) 67 (by rw [(geometry b).2];decide)
  rw [←raw,shared] at h
  exact h

theorem sharedStrip (b : Bool) :
    walk P (row b) 67=strobe ∧ bit (row b) strobe=b := by
  constructor
  · rw [row,track P (installed _)]
    exact shared b
  rw [bit,address b,row,preserved (installed _) _ _ (Int.le_refl _),(geometry b).1,
    ←raw,Int.add_comm]
  exact literal b

theorem swapped (b : Bool) : Signal (input (!b)) strobe (trial b) := by
  rw [←other b]
  exact switch (by simp [input]) (installed _) (address b)

theorem exchange (b : Bool) (i : Nat) :
    runOn b i=walk P (row (!b)) (67+i) := by
  rw [row,track P (installed _)]
  exact merge P 67 (by rw [(geometry (!b)).2];decide) (shared (!b)) (swapped b) i

theorem exchangedBit (b : Bool) (i : Nat) :
    trial b (runOn b i)=sample P (row (!b)) (67+i) := by
  rw [exchange,row,track P (installed _),record P (installed _)]
  have h := walkMono P (board (input (!b))) 67 (67+i) (by omega)
  have v : walk P (board (input (!b))) 67=strobe := shared (!b)
  rw [v] at h
  exact swapped b _ h (oneRay P _ _ (by rw [(geometry (!b)).2];omega))

theorem response (b : Bool) :
    reports P (trial b) strobe ↔ ¬Halts CTS.next CTS.halted (Penta.Match.initial b) := by
  rw [halts]
  cases b
  · refine iff_of_false ?_ (by simp)
    rintro ⟨i,h⟩
    have l : ∀ k,line P (input true) k≠[] := fun k => live k
    change alarm (runOn false i)=true at h
    rw [exchange,row,track P (installed _),Bool.not_false,always P _ l] at h
    contradiction
  · refine iff_of_true ⟨1,?_⟩ (by decide)
    change alarm (runOn true 1)=true
    rw [exchange,row,track P (installed _),Bool.not_true,←raw]
    exact (next false).mpr ((halts false).mpr rfl)

end Rule30.Penta.Keel.Match
