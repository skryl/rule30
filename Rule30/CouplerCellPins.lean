import Rule30.CouplerCellReplay
import Rule30.CouplerCompactWitness

/-! Physical witnesses for the first-sample bound and for the
longer 22-tick waiting input. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}

def near (j : Fin 5) : Nat :=
  [0x12b9aa,0x42a1aa,0x1c2d9aa,0xf7279aa,0x4b5d1aa].getD j.val 0

def board (a : Int) (v : Nat) := Compact.read a (fun _ => v) 0

theorem load {v : Nat} (e : v%1024=0x1aa) : Loaded (board a v) a :=
  ⟨Compact.base a (fun _ => v) 0,(Compact.packed ..).trans e⟩

theorem sharp (j : Fin 5) :
    let x := board a (near j)
    let n := j.val+1
    Sleep x a n ∧ FirstLow x a (2*n+4) ∧ run x (22*n) (a+10)=true := by
  have z : ∀l : Fin 5,near l%1024=0x1aa ∧ test (near l) 11 17 0x1f48a (l.val+1)=true :=
    by decide +kernel
  have h := load (a:=a) (z j).1
  obtain ⟨s,w⟩ := replay h (by decide) (Compact.packed ..) (z j).2
  exact ⟨s,alert h s w⟩

def far (u : Bool) := Compact.two 11 ^^^ (if u then 2^200 else 0)
def count (u : Bool) := if u then 81 else 272

theorem flip : far true=far false ^^^ 2^200 := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem real : ∀u : Bool,far u%1024=0x1aa ∧ test (far u) 22 15 0x4b8a (count u)=true :=
    by decide +kernel

theorem long (u : Bool) :
    Sleep (board a (far u)) a (count u) ∧
    word (run (board a (far u)) (22*count u+22)) a 15=0x4b8a :=
  replay (load (real u).1) (by decide) (Compact.packed ..) (real u).2

end Rule30.Coupler.Wicket.Cell
