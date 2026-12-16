import Rule30.CouplerAfterimage

/-! A single fixed four-label comparison program. The number
of extra dark ticks can be made arbitrarily large and divisible
by any positive prescribed modulus. -/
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
open TrackBeacon (Scheme)
open TrackBeacon.Residue (Uniform compare Stops)

theorem long {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    s.x≤boot P (Beacon.raw p s) := by
  have b (w : Word) : w.length≤Queue.body w := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons k w ih => rw [List.length_cons,Queue.body];omega
  have e : s.x≤Queue.body (Weave.input (Beacon.raw p s)) :=
    Nat.le_trans (TrackBeacon.Extent.small p s) (b _)
  rw [boot,epoch,Queue.formula,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_trans e (Nat.le_add_right _ _))
    (Nat.le_mul_of_pos_left _ (clock P).positive)

def model : Scheme where
  origin := Current.yard P
  date _ p s := boot P (Beacon.raw p s)
  seed _ p s := origin P (Beacon.raw p s)
  installed _ _ _ := rfl
  large _ := long

theorem uniform : Uniform model := by
  let S := (clock P).P
  apply TrackBeacon.Residue.model _ TrackBeacon.Residue.octal 0 S S
  intro n p s
  change S*Queue.launch 0 (TrackBeacon.Residue.rowWord (Universal.number p s))=_
  rw [Queue.formula,Nat.pow_zero,Nat.one_mul,TrackBeacon.Residue.octal_code,
    Nat.mul_add,Nat.mul_one,Nat.add_comm]

def tape (x y : Nat) := Beacon.raw compare ⟨0,x,y⟩

theorem alternative {m : Nat} (hm : 0<m) (N : Nat) :
    ∃x y d, N<x ∧ x<y ∧ N<d ∧ m∣d ∧
      ¬Stops ⟨0,x,x⟩ ∧ Stops ⟨0,y,x⟩ ∧
      boot P (tape y x)=boot P (tape x x)+d := by
  obtain ⟨x,y,a,b,c,f⟩ := TrackBeacon.Residue.matchPhase uniform hm N
  obtain ⟨k,e⟩ := TrackBeacon.Residue.offset (by omega) f
  refine ⟨x,y,m*k,a,b,by omega,⟨k,rfl⟩,?_,?_,e⟩
  · exact fun h => Nat.lt_irrefl _ ((TrackBeacon.Residue.exceeds ..).mp h)
  exact (TrackBeacon.Residue.exceeds ..).mpr b

end Rule30.Coupler.Afterimage
