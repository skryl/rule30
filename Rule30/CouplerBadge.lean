import Rule30.QueueVetoStrideDensity
import Rule30.CompassQueueFastBand
import Rule30.CouplerStampWord

/-! A bit stored outside the moving clock taps is preserved
as a class of finite orbits. No time displacement can imitate
its complement. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false

def top (s : Word) : Row := fun i =>
  if i=0 ∨ i= -↑s.length-4 then true
  else if i<0 then (s[(-i-1).toNat]?).getD false else false

theorem dark (s : Word) (i : Int) (h : i< -↑s.length-4) : top s i=false := by
  rw [top,if_neg (by omega),if_pos (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem pale (s : Word) (i : Int) (h : 0<i) : top s i=false := by
  rw [top,if_neg (by omega),if_neg (by omega)]

theorem high (s : Word) : top s 0=true := by simp [top]

theorem moving (s : Word) (t : Nat) (e : 0<t) :
    frame (top s) t (-↑s.length-4-2*↑t)≠top s (-↑s.length-4-2*↑t) := by
  rw [frame,HeadBoundary.clear e (fun i _ r => dark s i (by omega)),
    Int.sub_add_cancel,dark _ _ (by omega)]
  have h : top s (-↑s.length-4)=true := by simp [top]
  rw [h]
  decide

def crest (s : Word) : Clock where
  x := top s
  d := 0
  P := 1
  E := 0
  H := by
    intro i h
    have e := Pulse.dark (pale s) 1
    by_cases b : 0<i
    · rw [e.2 _ b,pale _ _ b]
    rw [show i=0 by omega]
    exact e.1
  B j := s.length+4+2*2^j
  L j := by
    rw [Nat.one_mul,show (0:Int)-↑(s.length+4+2*2^j:Nat)= -↑s.length-4-2*↑(2^j:Nat) by omega]
    exact moving _ _ (Nat.two_pow_pos _)

theorem first (s : Word) : (crest s).tap 0= -1 := by
  apply (Clock.change (crest s) 0).unique
  constructor
  · change frame (top s) 1 (-1)≠top s (-1)
    rw [show 1=(0:Nat)+1 by rfl,Pulse.update,Ruler.origin,show (-1:Int)+1=0 by decide,
      high,Bool.true_or,Bool.xor_true]
    simp
  intro i l
  exact (crest s).fixed _ _ (by change 0≤i;omega)

theorem deeper (s : Word) (j : Nat) : (crest s).tap j+↑j<0 := by
  induction j with
  | zero => rw [first];decide
  | succ j ih => have h := (crest s).decrease j;omega

end Rule30.Coupler.Badge
