import Rule30.DrumPitchLogicStream
import Rule30.PentaPitchSource

/-! A constant-rate read of raw lamps implements the selection in Pitch.
Each old block gets one group of five physical blocks. The return wire
is still an external requirement. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open Penta
open Triad (Token)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {Q : Type} {p : Counter.Program Q} {c : Pitch.Code Q}
    {v : Token Q} {k : Nat} {r : Bool}

def query (p : Counter.Program Q) (c : Pitch.Code Q) (v : Token Q) (k : Nat) : Query :=
  if Pitch.test p c v false k then some false
  else if Pitch.test p c v true k then some true else none

theorem bounds (h : Pitch.scheduled p c v r k) :
    2≤k ∧ k<15*c.size ∧ k%5=Pitch.column r := by
  obtain ⟨i,a,l,rfl⟩ := h
  have e : i<(Triad.emit p r v).length := by
    apply Nat.lt_of_not_ge
    intro g
    rw [List.getElem?_eq_none g] at l
    contradiction
  have := Triad.limit p r v
  have z := Pitch.aligned c r i a
  have b : 2≤Pitch.column r := by cases r <;> decide
  exact ⟨by omega,Pitch.bounded c r (by omega) a,z⟩

theorem select (p : Counter.Program Q) (c : Pitch.Code Q) (v : Token Q)
    (k : Nat) (r : Bool) : query p c v k=some r ↔ Pitch.scheduled p c v r k := by
  unfold query
  split
  · rename_i h
    have a := (Pitch.tests ..).mp h
    cases r with
    | false => exact iff_of_true rfl a
    | true =>
      refine iff_of_false (by decide) (fun b => ?_)
      have eq := (bounds a).2.2.symm.trans (bounds b).2.2
      contradiction
  rename_i h
  cases r <;> simp [Pitch.tests,show ¬Pitch.scheduled p c v false k from
    fun t => h ((Pitch.tests ..).mpr t)]

theorem unmasked (p : Counter.Program Q) (c : Pitch.Code Q) (v : Token Q)
    (k : Nat) (u : Data) :
    test u (sampleAt (query p c v) (Pitch.width c.size-6) k)=true ↔
      front u=true ∧ Pitch.scheduled p c v (rear u) k := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,sampleAt]
  split
  · rw [select]
  rename_i h
  have neg : ¬Pitch.scheduled p c v (rear u) k := by
    intro t
    have := bounds t
    have := c.large
    unfold Pitch.width at h
    omega
  simp [neg]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
