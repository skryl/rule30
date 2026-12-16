import Rule30.TrackStripeRead

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

theorem three (u : Word) : depth u 1=3 := by
  have y := ruler u 1 (by decide)
  rw [show level 1=0 from TrackSeed.levelAt 0,show 2*1=2 by rfl] at y
  have z := far u 0
  apply Nat.le_antisymm _ z
  apply Nat.le_of_not_gt
  intro e
  have f := y.2 (edge u-3) (by omega)
  have l := left u 1
  rw [Ruler.frame,blank u _ (.inl (by omega)),
    show edge u-3+↑(2:Nat)=edge u-↑(1:Nat) by omega,
    run,step,(left u 1).2 _ (by omega),l.1,localRule,Bool.true_or] at f
  cases f

/-- Fixed sites, measured from the first missing high at lab zero.
No length, rank or time-zero tape inspection occurs at this gate. -/
theorem head {b : Bool} {v : Word} {t : Nat} (g : Trigger (b::v) t) :
    let x := input (b::v)
    run x t (-1)= !b ∧ run x (t+2) 1=b ∧ run x (t+4) 3= !b := by
  dsimp only
  have z := First.unique g (lowAt (b::v))
  have a : epoch (b::v)+2^0=t := by rw [formula,Nat.pow_zero];omega
  have c : epoch (b::v)+3*2^0=t+2 := by rw [formula,Nat.pow_zero];omega
  have e := dual (u:=b::v) (j:=0) (v:=v) (b:=b)
    (show epoch (b::v)=launch 0 (b::v) from rfl)
  rw [a,c] at e
  have y := e.1.path.west
  have p := e.1.literal
  have q := e.2.literal
  unfold start at y;unfold raw at p q
  rw [three] at y p q
  rw [show delay 3=2 by rfl] at p q
  unfold origin edge at y p q
  rw [show -(body (b::v):Int)+↑t-↑(3:Nat) = -1 by omega] at y
  rw [show -(body (b::v):Int)+↑t-↑(3:Nat)+↑(2:Nat)=1 by omega] at p
  rw [show -(body (b::v):Int)+↑(t+2:Nat)-↑(3:Nat)+↑(2:Nat)=3 by omega] at q
  exact ⟨y,p,q⟩

/-- The single lab column already yields the first queue symbol.
Sample one tick after the trigger and invert the bit. -/
theorem vertical {b : Bool} {v : Word} {t : Nat} (g : Trigger (b::v) t) :
    run (input (b::v)) (t+1) 0= !b := by
  have y : run (input (b::v)) t 0=false := g.2.1
  have z := First.unique g (lowAt (b::v))
  have q := (oscillator (u:=b::v) (by simp) t).2.1
  have l := even (b::v)
  unfold edge at l
  rw [show origin (b::v) t-1=1 by unfold origin edge;omega,decide_eq_false (by omega)] at q
  rw [run,step,show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,
    (head g).1,y,q,localRule,Bool.false_or,Bool.xor_false]

end Rule30.TrackStripe
