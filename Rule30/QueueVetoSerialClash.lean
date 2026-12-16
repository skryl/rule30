import Rule30.QueueVetoSerialWest

/-! A real reset cannot occur on the western half of a row that
has already latched indefinitely. The repeated Vane base and
the public Flare strip have incompatible periods. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open Rotor.Front.Pair.Compass.Queue.Flare (bit same)

def Clear (x : Row) (s : Nat) :=
  ∀u<2097152,∀j : Int,-143≤j → j<0 → run x (s+u) j=Chorus.background u (j-279)

theorem latched {x : Row} {d : Nat} (h : Chorus.Fits (run x d))
    (n : Nat) (j : Int) (l : j<0) :
    run x (d+1+1034844+1048576*n) j=run x (d+1+1034844+1048576*n+1048576) j := by
  have a := Chorus.landing h
  have v := ((Xnor.loop a n).base _ l).trans ((Xnor.loop a (n+1)).base _ l).symm
  rw [Nat.mul_succ,←Nat.add_assoc] at v
  rw [Nat.add_assoc (d+1) 1034844, Nat.add_assoc (d+1),run_add x (d+1),run_add x (d+1),run]
  exact v

theorem clear {x : Row} {s H : Nat} (h : 1≤H) (z : 2097576≤deadline H) :
    Clear (prepare x s H) s := by
  intro u l j b w
  have f := (wire (run x s) H h).input.toReadyAt
  rw [run_add,loaded _ _ _ h,face]
  have r := Chorus.rays f u (j-279) (by omega)
  rw [Int.sub_add_cancel] at r
  exact r.trans (Chorus.westRun f (by omega) (by omega))

theorem incompatible {x : Row} {d s : Nat} (h : Chorus.Fits (run x d))
    (z : d+1+1034844≤s) (c : Clear x s) : False := by
  let n := (s-(d+1+1034844)+1048575)/1048576
  let u := d+1+1034844+1048576*n-s
  have b : u<1048576 ∧ d+1+1034844+1048576*n=s+u := by unfold u n;omega
  let j : Int := (242-39*↑u)%143-143
  have a : -143≤j ∧ j<0 := by unfold j;omega
  have e := latched h n j a.2
  rw [b.2,Nat.add_assoc,c _ (by omega) _ a.1 a.2,c _ (by omega) _ a.1 a.2,
    Chorus.background,Chorus.background] at e
  have k : bit 1=bit 40 := by
    refine Eq.trans (Rotor.Front.Pair.Compass.Queue.Flare.same ?_) (e.trans (Rotor.Front.Pair.Compass.Queue.Flare.same ?_)) <;> unfold j <;> omega
  exact (show bit 1≠bit 40 by decide) k

namespace Setup

variable (a : Setup)

theorem fitted (i : Nat) :
    Chorus.Fits (run (a.stage (i+1)).deck.x (a.handoff (a.stage i))) := by
  let m := a.stage i
  change Chorus.Fits (run (prepare m.deck.x (a.openAt m) (a.size m)) (a.openAt m+deadline _))
  rw [run_add,loaded _ _ _ (a.tall m)]
  exact Chorus.covered (wire _ _ (a.tall m)).input.toReadyAt

theorem long (m : Stage) : 2097576≤deadline (a.size m) := by
  let k := a.command m
  have l := a.rankAfter m
  have e : 2^24≤Rekey.span a.p k := by
    unfold Rekey.span
    rw [show (8:Nat)=2^3 by decide,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have z : a.ticket m≤k := a.grows _
    unfold ticket at z
    omega
  have u := large (m.deck.axis k) (Deck.budget a.p k m.limit) k
    (m.deck.residue a.p a.w k)
  have t : 32*((-m.deck.axis k).toNat+m.limit+2*Rekey.span a.p k+1000)≤a.openAt m := by
    change _≤32*retry (m.deck.axis k) (Deck.budget a.p k m.limit) k (m.deck.residue a.p a.w k)
    apply Nat.mul_le_mul_left
    unfold offset Deck.budget at u
    unfold Deck.budget
    omega
  have g : cut (a.openAt m) (a.size m)=m.deck.axis k := a.gate _
  unfold cut at g
  rw [height] at g
  unfold deadline
  omega

theorem resets (i : Nat) : Clear (a.stage (i+1)).deck.x (a.startAt i) :=
  clear (a.tall _) (a.long _)

theorem delay (i : Nat) : a.handoff (a.stage i)+1+1034844≤a.startAt (i+1) := by
  have h := (a.calendar i).2.2.2
  have k := a.calendar (i+1)
  unfold finish Chorus.lag at h
  change a.startAt i+deadline (a.heightAt i)+1+1034844≤_
  omega

theorem changes (i : Nat) : (a.stage (i+1)).deck.x≠(a.stage (i+1+1)).deck.x := by
  intro e
  have h := a.fitted i
  rw [e] at h
  exact incompatible h (a.delay i) (a.resets _)

theorem noWest : ¬Western a.ocean := by
  intro g
  obtain ⟨i,l⟩ := a.periodic.mp g
  exact a.changes i ((l i (by omega)).trans (l (i+1) (by omega)).symm)

end Setup

end Rule30.QueueVeto.Serial
