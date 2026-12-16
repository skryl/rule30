import Rule30.CouplerChorusEdge

/-! For any finite count, the same positive computation contains
arbitrarily late two-column admissions with that many disjoint
packets on the receiving column. On nonhalting computations every
selected pair rejects. The chosen pair varies with the trials. -/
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

def Recorded (x : Row) (z s : Int) (K : Nat) :=
  ∃t,Wake x z t ∧ Hear (run x t) s ∧
    ∃a : Nat → Nat,(∀i,a i<a (i+1)) ∧ ∀i,i≤K → t<a i ∧ pulse x s (a i)

variable {Q w : Word} {j n K : Nat}

theorem record (h : 67≤j) (v : Train Q w j n K) :
    Recorded ((Current.encode Q).row w) (wakeSite Q w j n) (station Q w j n) K := by
  have g := head h v
  have l := (Current.geometry _ (Current.enough (P:=Q) h)).1
  refine ⟨_,raisedAt _ _ _ _,?_,arrive Q w j n,increasing Q w j n,
    fun i k => ⟨?_,(v i k).pulseAt⟩⟩
  · rw [Current.installed]
    have r := g.2 _ (Nat.zero_le _)
    rw [Current.Heard,run,line] at r
    exact r
  rw [receipt]
  omega

theorem rejects {x : Row} {z s : Int} (g : ¬ Admits x z s) : ¬Recorded x z s K := by
  rintro ⟨t,h,v,_⟩
  exact g ⟨t,h,v⟩

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem unbounded (d : Halts (Two.step p) (Two.stopped p) z) :
    let u := Beacon.raw p z
    ∃i,selected u i ∧ ∀K N,∃n,N≤n ∧
      Train P u (index i) n K ∧
      Recorded ((Current.encode P).row u) (wakeSite P u (index i) n)
        (station P u (index i) n) K := by
  obtain ⟨i,g,f⟩ := Surge.sender p z d
  have h : 67≤index i := by unfold index;omega
  refine ⟨i,g,fun K N => ?_⟩
  obtain ⟨n,l,_,r⟩ := wide f.fires h N K
  exact ⟨n,l,r,record h r⟩

theorem no (d : ¬Halts (Two.step p) (Two.stopped p) z) (i n : Nat)
    (g : selected (Beacon.raw p z) i) :
    ¬Admits ((Current.encode P).row (Beacon.raw p z))
      (wakeSite P (Beacon.raw p z) (index i) n)
      (station P (Beacon.raw p z) (index i) n) := by
  rw [receives]
  exact Current.blocked p z d i g n _ (Nat.zero_le _)

theorem fixed (K N : Nat) :
    let u := Beacon.raw p z
    (∃i n,N≤n ∧ selected u i ∧
      Recorded ((Current.encode P).row u) (wakeSite P u (index i) n)
        (station P u (index i) n) K) ↔ Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · rintro ⟨i,n,_,g,w⟩
    exact Classical.byContradiction (fun d => rejects (no p z d i n g) w)
  intro h
  obtain ⟨i,g,f⟩ := unbounded p z h
  obtain ⟨n,l,_,r⟩ := f K N
  exact ⟨i,n,l,g,r⟩

end Rule30.Coupler.Chorus
