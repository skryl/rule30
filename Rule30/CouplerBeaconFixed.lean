import Rule30.CouplerBeaconOrbit
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! One compiled Twin table and one offset even across changes
of the simulated program. The sweep clock is still external. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state)
open Return (table prog begin atStep out standing)
open Weave (Machine clock)
open Queue (launch panel Panel)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)

open Weave.Counter (Program)
variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem twin (n : Nat) :
    Seen (Twin.symbols m) (Twin.payload p) (Twin.word p s) n
      (seed (machine (Twin.payload p)) (Twin.word p s)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨f,d⟩ := Twin.compact_correct p s
  exact (correct _ _ ((Twin.symbols m).represents _ (Twin.present s))
    f (Twin.nonempty p) n).trans d

def board := Twin.symbols Universal.size
def raw := Twin.word Universal.program (Universal.initial p s)

theorem width : cell board=2097155 ∧ offset board=16777241 := by
  simp only [offset,cell,slot,board,Twin.Fixed.base]
  decide

theorem fixed (n : Nat) :
    Seen board Twin.Fixed.P (raw p s) n (Twin.Fixed.row p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (twin Universal.program (Universal.initial p s) n).trans (Universal.fixed p s)

theorem contact (d : Halts (Two.step p) (Two.stopped p) s) :
    ∃ k, ((machine Twin.Fixed.P).state (false,raw p s) k).1=true ∧
      let j := clock (table Twin.Fixed.P) (false,raw p s) k+16777241
      Fires Twin.Fixed.P (raw p s) j false ∧
      ∀n,watch Twin.Fixed.P (raw p s) j n (Twin.Fixed.row p s)=true := by
  obtain ⟨f,z⟩ := Twin.compact_correct Universal.program (Universal.initial p s)
  have r := board.represents (Twin.controller Universal.program) (Twin.present (Universal.initial p s))
  obtain ⟨k,h,e⟩ := exhausted _ _ r f (Twin.nonempty Universal.program)
    (z.mpr ((Universal.fixed p s).mpr d))
  rw [←width.2]
  exact ⟨k,h,e,reading e⟩

theorem permanent (d : ¬Halts (Two.step p) (Two.stopped p) s) (i : Nat) :
    ∃ k,i≤k ∧ ((machine Twin.Fixed.P).state (false,raw p s) k).1=true ∧
      let j := clock (table Twin.Fixed.P) (false,raw p s) k+16777241
      Fires Twin.Fixed.P (raw p s) j true ∧
      ∀n,watch Twin.Fixed.P (raw p s) j n (Twin.Fixed.row p s)=false := by
  obtain ⟨f,z⟩ := Twin.compact_correct Universal.program (Universal.initial p s)
  have r := board.represents (Twin.controller Universal.program) (Twin.present (Universal.initial p s))
  have y := mt (z.trans (Universal.fixed p s)).mp d
  obtain ⟨k,h,e⟩ := continues _ _ r f (Twin.nonempty Universal.program) y i
  have t := active _ _ r f (Twin.nonempty Universal.program) y k e
  rw [←width.2]
  exact ⟨k,h,e,t,reading t⟩

end Rule30.Coupler.Beacon
