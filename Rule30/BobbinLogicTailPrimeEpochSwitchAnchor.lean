import Rule30.BobbinLogicTailPrimeEpochSwitchAge

/-!
Reposition the initial finite patch by a multiple of twenty. The
west edge now lies in a known twenty-site band, and the phase of the
periodic east exterior is unchanged. The detector travels at speed
one to the west and never needs the installation shift as input.
-/
namespace Rule30.Grid.Revisit.Visit.Three.SyncWest
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def displacement (a : Nat) := 20*(2*a/20)
def rest (a : Nat) : Fin 20 := ⟨2*a%20,by omega⟩

def anchor (x : Row) (a : Nat) : Row := fun z => frame x a (z-↑(displacement a))

def camera (x : Row) (t : Nat) : Row := fun j => Rule30.run x t (j-↑t)

theorem translated (x : Row) (a t : Nat) (z : Int) :
    frame (anchor x a) t z=frame x (a+t) (z-↑(displacement a)) := by
  induction t generalizing z with
  | zero => rw [Ruler.origin,Nat.add_zero];rfl
  | succ t ih =>
    rw [←Nat.add_assoc,drift,drift,ih,ih,ih,
      show z+1-↑(displacement a)=z-↑(displacement a)+1 by omega,
      show z+2-↑(displacement a)=z-↑(displacement a)+2 by omega]

theorem captured (x : Row) (a t : Nat) :
    camera (anchor x a) t=(fun j => west x (a+t) (j+↑(rest a).val)) := by
  funext j
  have e := translated x a t (j-2*↑t)
  rw [Ruler.frame,show j-2*↑t+↑t=j-↑t by omega] at e
  rw [camera,e,west]
  unfold displacement rest
  congr 1
  dsimp only
  omega

variable {x : Row}

theorem exterior (h : Fresh x) (a : Nat) (p : a%12=0) :
    (∀z : Int,z< -60 → anchor x a z=false) ∧
    (∀z : Int,↑(displacement a)<z → anchor x a z=wind 11 z) := by
  constructor
  · intro z l
    have e := congrFun (captured x a 0) z
    simp only [camera,Int.natCast_zero,Int.sub_zero,run,Nat.add_zero] at e
    rw [e,(h.border a).1 _ (by omega)]
  intro z l
  rw [anchor,h.east.stays a _ (by omega),wind,wind,phaseBit,phaseBit,
    show (11+a)%12=11%12 by omega,
    show (z-↑(displacement a)-1).toNat%20=(z-1).toNat%20 by
      unfold displacement at *
      omega]

/-- Equality at exactly one chosen virtual age. The window is fixed
    before the input is loaded and the equivalence holds at every tick. -/
theorem exact_age (h : Fresh x) (target a t : Nat) :
    signal x target (camera (anchor x a) t)=true ↔ target=a+t := by
  rw [captured]
  exact detects h _ _ _

end Rule30.Grid.Revisit.Visit.Three.SyncWest
