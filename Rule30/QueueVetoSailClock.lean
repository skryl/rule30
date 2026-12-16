import Rule30.QueueVetoSailRanks

/-! A mathematical extension of each post-contact rank clock
back to the reader's common origin. No clock correction appears
in the sampled trajectory or in the stationary alarm. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

namespace Job

variable (u : Job)

def sample : View := fun t k => Ruler.frame u.post t (u.clock.tap k)
def adjustment (k : Nat) := (2^(k+1)-1)*u.epoch
def model : View := fun t k =>
  if k<3 then Swell.scene u.p u.q t k else u.sample (t+u.adjustment k) k

theorem invert (t k : Nat) : u.sample (t+2^k) k=(!u.sample t k) := by
  have h := (Ruler.front (u.edge k) t).1
  rw [←Ruler.add,Nat.add_comm (2^k)] at h
  exact Bool.eq_not_of_ne h

theorem period (t k m : Nat) : u.sample (t+2^(k+1)*m) k=u.sample t k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,
      show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,u.invert,u.invert,Bool.not_not]
    rwa [show 2^k+2^k=2^(k+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem toggle (t k : Nat) : u.model (t+2^k) k=(!u.model t k) := by
  by_cases l : k<3
  · simp only [model,if_pos l,Swell.toggle]
  simp only [model,if_neg l]
  rw [show t+2^k+u.adjustment k=t+u.adjustment k+2^k by omega,u.invert]

theorem counts (n : Nat) : Counts u.model n := by
  intro i _ t l
  suffices g : u.model t i=u.model 0 i from
    ⟨g,(u.toggle t i).trans (congrArg (!·) g)⟩
  obtain ⟨m,rfl⟩ := l
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^(i+1)=2^i+2^i by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggle,toggle,Bool.not_not]
    rwa [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem physical {k t : Nat} (l : 3≤k) (e : u.epoch≤t) : u.view t k=u.model t k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [model,if_neg (by omega),adjustment,Nat.sub_mul,Nat.one_mul]
  have h : u.epoch≤2^(k+1)*u.epoch :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k.succ)
  rw [show u.epoch+m+(2^(k+1)*u.epoch-u.epoch)=m+2^(k+1)*u.epoch by omega,u.period]
  rw [view,←Nat.add_assoc,show 1+u.epoch=u.contact from rfl,u.future,sample,Ruler.frame,
    ←u.readdress l]
  congr 1
  omega

theorem key {k : Nat} (g : 3≤k) (l : k≤Surf.extent u.w) :
    u.model 0 k=Surf.scene u.a u.b u.w 0 k := by
  let t := 2^(k+1)*u.epoch
  have e : u.epoch≤t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k.succ)
  have d : 2^(k+1) ∣ t := Nat.dvd_mul_right _ _
  have v := (u.counts (k+1) k (by omega) t d).1
  have r := (Surf.counts u.a u.b u.w (k+1) k (by omega) t d).1
  rw [←v,←u.physical g e,u.bank g l,Surf.large _ _ _ g,r,←Surf.large _ _ _ g]

theorem gate : u.model 0 3=false := by
  rw [u.key (by decide) (by unfold Surf.extent;omega),Surf.large _ _ _ (by decide)]
  exact Surf.boot u.a u.b u.w 3

theorem secondBit : u.model 0 2=u.q := Swell.boot u.p u.q 2

end Job

end Rule30.QueueVeto.Sail
