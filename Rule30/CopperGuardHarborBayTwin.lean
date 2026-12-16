import Rule30.CopperGuardHarborBayPulse
import Rule30.CopperGuardHarborTwinResult
/-! The diagnostic edit can be postponed to any ten-tick
boundary after absorption in the low autonomous run. The unedited
high run stops via an actual Bay command. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

theorem prepared (b : Bool) : Ready (Twin.start b) := by
  refine ⟨(load (Twin.survived b).1).1,?_⟩
  rw [Twin.start,pack]
  cases b <;> decide +kernel

theorem high : Stops (Twin.start true) 1654 := by
  have e := (Twin.date true 16566).mpr ⟨rfl,rfl⟩
  obtain ⟨k,s,l⟩ := (prepared true).time.mp e
  rw [show k=1654 by omega] at s
  exact s

theorem low : (∀k,result (Twin.start false) k≠none) ∧
    Locked (sample (Twin.start false) 1656) := by
  have q : Quiet (Twin.start false) :=
    fun _ e => Bool.false_ne_true ((Twin.autonomous false).mp ⟨_,e⟩)
  have a := Twin.absorbed false
  rw [Twin.ordinary,←run_add,
    show 2560+10*(Twin.rounds false false-256)=10*1656 by decide] at a
  exact ⟨(prepared false).quiet.mp q,((prepared false).boot.every 1656).1,a⟩

theorem delayed (k : Nat) :
    let y := sample (Twin.start false) (1656+k)
    Quiet y ∧ y 10=false ∧ raised y 10=true ∧
    Stops (raised y) 6 ∧ FirstPair (raised y) 1 86 := by
  have q : Locked (sample (Twin.start false) (1656+k)) := by
    rw [sample,Nat.mul_add,run_add]
    exact low.2.returns k
  exact ⟨q.2.quiet q.1,q.reset.1,q.pulse.2,fired q.pulse.1.boot q.start⟩

end Bay

end Rule30.Copper.GuardHarbor
