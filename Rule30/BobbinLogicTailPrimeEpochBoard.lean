import Rule30.BobbinLogicTailPrimeEpochPair
import Rule30.SelectorWeightedPhysical

/-!
One raw site for each weighted input. The two neighboring register cells
are sampled on the unmodified ordinary Rule 30 orbit. The release date
depends on the quotient and the sample sites move with time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {x s : Tape} {n i j : Nat} {b : Bool}

theorem armed (q : Future x n ((stack i).reverse++fence)) :
    Running x n i false := by
  obtain ⟨p,f⟩ := Live.split q
  rw [At,stack,train_size] at p
  rw [stack,train_size] at f
  have e : fence=register false++digits "121222012201220" := rfl
  rw [e] at f
  exact ⟨p,⟨(divide f).1⟩⟩

/-- Two actual neighboring cells of a row. -/
def cells (y : Row) (n t : Nat) :=
  pair (Rule30.run y t (↑t-↑n)) (Rule30.run y t (↑t-↑(n+1 : Nat)))

theorem cellValue (x : Tape) (n t : Nat) :
    cells (RingScan.row x) n t=read2 (steps x t) n := by
  rw [←RingScan.run_eq]
  simp [cells,read2,atTime,Cascade.frame]

theorem physical (w : List Nat) (a s : Tape) (e : Weighted.total w a=2*i+b.toNat) :
    let sample := cells (Weighted.board w a (load s)) (Weighted.cut w+14)
    let t := Weighted.ticks w+(7+24*i)
    let z := read2 s 0+code i
    sample t=z ∧ sample (t+9)=gate z b ∧ sample (t+11)=write z b := by
  obtain ⟨h,d⟩ := Weighted.prepared w a (load s)
  rw [e] at h
  have p := update (by unfold Weighted.cut;omega) (armed h) d
  dsimp only
  rw [Weighted.board,cellValue,cellValue,cellValue,Nat.add_assoc (Weighted.ticks w),Nat.add_assoc (Weighted.ticks w),
    steps_add _ (Weighted.ticks w),steps_add _ (Weighted.ticks w),steps_add _ (Weighted.ticks w)]
  exact p

end Field.Pair.Prime.Epoch.Half
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
