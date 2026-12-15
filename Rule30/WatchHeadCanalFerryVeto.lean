import Rule30.WatchHeadCanalFerryFlight

/-! Cutting the generated contact restores the exact original
pulse train. Flipping any later relay register has the same
effect, independently of how many stages separate them. -/
namespace Rule30.SparseTag.Tide.Ferry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def interrupt (i : Nat) := flipCell (flight B xs n b i) (cell B xs n i)

theorem single (i : Nat) (j : Int) :
    interrupt B xs n b i j≠flight B xs n b i j ↔ j=cell B xs n i := by
  by_cases h : j=cell B xs n i <;> simp [interrupt,flipCell,trial,h]

variable (a : size xs.length n≤B)
include a

theorem reversal (i : Nat) (l : i≤count B xs n) :
    let z := interrupt B xs n b i
    (Prefix.alarm.eventually z ↔ b=false) ∧ ((∃t,lost z t) ↔ b=false) ∧
    (b=true → Silent z (time xs n+11*i)) := by
  have h := gate B xs n b a i l (x:=interrupt B xs n b i) (fun j u =>
    by rw [interrupt,flipCell,trial,if_neg (by omega)])
  have f : interrupt B xs n b i (cell B xs n i)=(!b) := by
    rw [interrupt,flipCell,trial,if_pos rfl,journey B xs n b a i l]
  dsimp only at h
  simpa only [f,Bool.not_eq_true',Bool.not_eq_false'] using h

theorem intervention :
    let q := clock B xs n b
    let x := Fork.cut q (address xs.length n+1) (time xs n)
    (Prefix.alarm.eventually x ↔ b=false) ∧ ((∃t,lost x t) ↔ b=false) ∧
    (b=true → Silent x (time xs n)) := by
  dsimp only
  rw [Fork.cut,location B xs n b a,actual]
  have h := reversal B xs n b a 0 (Nat.zero_le _)
  simpa only [interrupt,flight,sample,cell,Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,
    Int.sub_zero,Nat.add_zero] using h

omit a in
theorem erased :
    let q := clock B xs n true
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock B xs n true) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank B xs n)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

end Rule30.SparseTag.Tide.Ferry
