import Rule30.CouplerAfterimageTest

/-! Genuine Chorus reports on the positive instance reproduce
both stationary tests on the nonhalting instance. They need not
be genuine command opportunities of the latter. -/
namespace Rule30.Coupler.Afterimage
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
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Track.Twin.Fixed (P)
open TrackBeacon.Residue (compare Stops)
open Chorus (Recorded Count waitTicks)
open Surge (selected index)

variable {Q u v : Word} {d j : Nat}

theorem waitLong (Q u : Word) (j n : Nat) : n≤time Q u j n := by
  have p : 0<scale j := Nat.two_pow_pos _
  unfold time stamp
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ p)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (clock Q).positive))

theorem firstAt (Q u : Word) (j n : Nat) :
    station Q u j n+↑(waitTicks Q j)=wakeSite Q u j n := by
  unfold station pin Chorus.waitTicks wakeSite Chorus.east
  omega

def Evidence (w : Word) (z s : Int) (j K : Nat) :=
  let x := (encode P).row w
  Recorded x z s K ∧ Count x s (waitTicks P j) K

theorem copied (g : boot P v=boot P u+d) (h : 67≤j)
    (K n : Nat) (a : waitTicks P j≤n) (r : Chorus.Train P v j n K) :
    let s := station P v j n
    let z := wakeSite P v j n
    Evidence v z s j K ∧
    Evidence u (z-39*↑d) (s-39*↑d) j K := by
  have q := waitLong P v j n
  have l : edge P v≤wakeSite P v j n := by unfold edge wakeSite;omega
  have e : edge P v≤station P v j n := by
    have w := firstAt P v j n
    unfold edge wakeSite at *
    omega
  have x := Chorus.record h r
  have y := Chorus.column h r
  have b := translated g e
  exact ⟨⟨x,y⟩,b.actual (translated g l) x,b.one y⟩

theorem counterfeit {m : Nat} (e : 0<m) (N : Nat) :
    ∃x y d,N<x ∧ x<y ∧ N<d ∧ m∣d ∧
      ¬Stops ⟨0,x,x⟩ ∧ Stops ⟨0,y,x⟩ ∧
      ∃i,selected (tape y x) i ∧
      ∀K L,∃n,L≤n ∧
        let j := index i
        let s := station P (tape y x) j n
        let z := wakeSite P (tape y x) j n
        Evidence (tape y x) z s j K ∧
        Evidence (tape x x) (z-39*↑d) (s-39*↑d) j K := by
  obtain ⟨x,y,d,a,b,c,l,r,g,w⟩ := alternative e N
  obtain ⟨i,k,t⟩ := Chorus.unbounded compare ⟨0,y,x⟩ g
  refine ⟨x,y,d,a,b,c,l,r,g,i,k,fun K L => ?_⟩
  obtain ⟨n,p,f,_⟩ := t K (L+waitTicks P (index i))
  exact ⟨n,by omega,copied w (by unfold index;omega) K _ (by omega) f⟩

end Rule30.Coupler.Afterimage
