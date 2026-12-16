import Rule30.CouplerChorusVeto

/-! One stationary site per trial. Count a fixed number of ticks
from its first high and then use only its own history. The size
of this countdown can grow with the selected rank. -/
namespace Rule30.Coupler.Chorus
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
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Weave.Counter (Program)
open Surge (selected index)
open Track.Twin.Fixed (P)

def Count (x : Row) (s : Int) (δ K : Nat) :=
  ∃t,Wake x s t ∧ Hear (run x (t+δ)) s ∧
    ∃a : Nat → Nat,(∀i,a i<a (i+1)) ∧ ∀i,i≤K → t+δ<a i ∧ pulse x s (a i)

theorem column {Q w : Word} {j n K : Nat} (h : 67≤j) (v : Train Q w j n K) :
    Count ((Current.encode Q).row w) (station Q w j n) (waitTicks Q j) K := by
  obtain ⟨t,y,g,q⟩ := record h v
  rw [unique y (raisedAt _ _ _ _)] at g q
  refine ⟨_,atStation _ _ _ _ h,?_,?_⟩ <;>
    rw [Nat.sub_add_cancel (ready _ _ _ _ h)]
  · exact g
  exact q

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem det (K N : Nat) :
    let w := Beacon.raw p z
    (∃i n,N≤n ∧ selected w i ∧
      Count ((Current.encode P).row w) (station P w (index i) n) (waitTicks P (index i)) K)
      ↔ Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · rintro ⟨i,n,_,g,t,h,a,_⟩
    have u : 67≤index i := by unfold index;omega
    have e := (localTest P (Beacon.raw p z) (index i) n u).mp ⟨t,h,a⟩
    exact Classical.byContradiction (fun d => Current.blocked p z d i g n _ (Nat.zero_le _) e)
  intro h
  obtain ⟨i,g,f⟩ := unbounded p z h
  obtain ⟨n,l,r,_⟩ := f K N
  exact ⟨i,n,l,g,column (by unfold index;omega) r⟩

theorem duration (i : Nat) : i≤waitTicks P (index i) := by
  have l := (Current.spanEq P (index i)).2
  have h := (Current.geometry _
    (Current.enough (P:=P) (by unfold index;omega : 67≤index i))).2.1
  unfold waitTicks
  unfold rank index at *
  omega

end Rule30.Coupler.Chorus
