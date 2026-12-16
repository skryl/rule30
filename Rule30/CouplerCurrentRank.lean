import Rule30.CouplerCurrentCode
import Rule30.CouplerCurrentReach

/-! Match the unaltered raw header orbit at every genuine
marker. Times and positions below describe the orbit. Neither
the trial index nor the marker is an argument to the encoder. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable (P u : Word) (j n : Nat)

def stamp := mark P u j+scale j*n
def time := (clock P).P*stamp P u j n
def line := run (setup P u) (time P u j n)
def pin := -1+offset P u+↑(time P u j n)
def span := (-1-(clock P).tap (rank j)).toNat
def station := pin P u j n-13*↑(hops (span P j))
def refRow : Row := fun i => yard P (i-pin P u j n-1)

theorem pinLow : live (refRow P u j n) (pin P u j n) := by
  constructor
  · intro i h
    rw [refRow,(openPin P).1 _ (by omega)]
    apply congrArg bit;omega
  rw [refRow,Int.sub_self,show (0:Int)-1= -1 by decide]
  exact (openPin P).2

theorem spanEq : -1-↑(span P j)=(clock P).tap (rank j) ∧ rank j≤span P j := by
  have g := far P (rank j)
  unfold span
  omega

theorem align (i : Int) :
    line P u j n i=(clock P).row (epoch u+stamp P u j n) (i-pin P u j n-1) := by
  rw [←place]
  unfold line pin time
  apply congrArg (run _ _)
  omega

theorem range (k : Nat) (e : 2^(rank j+k+1) ∣ epoch u+stamp P u j n) :
    Range (line P u j n) (refRow P u j n) (pin P u j n) (span P j+k) := by
  intro i l
  have v := slope P (rank j) (k+1)
  rw [←Nat.add_assoc] at v
  have z := (spanEq P j).1
  have h : (clock P).tap (rank j+k+1)<i-pin P u j n-1 := by omega
  obtain ⟨m,a⟩ := e
  have t := (clock P).periodic 0 _ m _ h
  rw [Nat.zero_add,Clock.zero] at t
  rw [align,a,t]
  rfl

theorem fault (m : Nat)
    (e : epoch u+stamp P u j n=scale j*m+2^(rank j)) :
    Rightmost (line P u j n) (refRow P u j n) (pin P u j n-↑(span P j)) := by
  have b := (spanEq P j).1
  have g := (clock P).front (scale j*m) (rank j)
  have a : 2^(rank j+1)∣scale j*m := Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by unfold rank;omega : rank j+1≤3*j+3)) _
  obtain ⟨q,w⟩ := a
  have r (i : Int) (l : (clock P).tap (rank j)≤i) :
      (clock P).row (scale j*m) i=yard P i := by
    have d := (clock P).decrease (rank j)
    have t := (clock P).periodic 0 (rank j+1) q i (by omega)
    rw [Nat.zero_add,Clock.zero,←w] at t
    exact t
  constructor
  · rw [align,e,refRow,show pin P u j n-↑(span P j)-pin P u j n-1=
      (clock P).tap (rank j) by omega,←r _ (Int.le_refl _)]
    exact g.1
  intro i l
  rw [align,e,g.2 _ (by omega),r _ (by omega)]
  rfl

end Rule30.Coupler.Current
