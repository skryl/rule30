import Rule30.CouplerCurrentRank

/-! A real low head drives arbitrarily many correctly timed
westbound 010 reports. A high head forces rejection, regardless
of the other tape bits or the column's subsequent behavior. -/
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

variable {P u : Word} {j n : Nat} {b : Bool}

def Heard (P u : Word) (j n a : Nat) :=
  Hear (run (line P u j n) a) (station P u j n)

def Report (P u : Word) (j n : Nat) :=
  First (line P u j n) (station P u j n) (26*hops (span P j)) ∧
    ∀a,a≤span P j/4 → Heard P u j n a

theorem enough (h : 67≤j) : 200≤span P j := by
  have g := (spanEq P j).2
  unfold rank at g
  omega

theorem send (h : 67≤j) (k : 2^(rank j+80+1)∣epoch u+stamp P u j n) :
    Report P u j n := by
  have y := range P u j n 80 k
  have e := enough (P:=P) h
  exact ⟨(carried (pinLow ..) y e (Nat.zero_le _)).2,
    fun _ l => (carried (pinLow ..) y e l).1⟩

theorem date (f : Fires P u j b) :
    ∃m,∀n,epoch u+stamp P u j n=scale j*(m+n)+Surge.bias j b := by
  obtain ⟨m,_,v⟩ := Surge.aligned f 0
  refine ⟨m,fun n => ?_⟩
  rw [epoch,stamp,←Nat.add_assoc,v,Nat.mul_add,Nat.add_right_comm]

theorem defer (f : Fires P u j false) (h : 67≤j) (N : Nat) :
    ∃n,N≤n ∧ n<N+2^79 ∧ Report P u j n := by
  obtain ⟨m,v⟩ := date f
  let r := (m+N+2^79-1)/2^79
  have lr : m+N≤2^79*r ∧ 2^79*r<m+N+2^79 := by unfold r;omega
  refine ⟨2^79*r-m,by omega,by omega,send h ?_⟩
  rw [v,Surge.bias,if_neg (by decide),Nat.add_zero,Nat.add_sub_of_le (by omega)]
  refine ⟨r,?_⟩
  rw [←Nat.mul_assoc,scale,←Nat.pow_add,show rank j+80+1=3*j+3+79 by unfold rank;omega,Nat.add_zero]

theorem silence (f : Fires P u j true) (h : 67≤j) (n a : Nat)
    (l : a≤span P j/4) : ¬Heard P u j n a := by
  obtain ⟨m,v⟩ := date f
  exact stopped (pinLow ..) (fault P u j n (m+n) (v n)) (enough h) l

end Rule30.Coupler.Current
