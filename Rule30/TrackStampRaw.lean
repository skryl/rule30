import Rule30.TrackStampProbe

/-! The repeated probes all use the very same moving rank.
This comparison uses raw Rule 30 cells on an installed Queue clock
with its reference polarity. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue (body launch)
open Ruler (frame)

def sample (c : Clock) (d k : Nat) :=
  let j := 3*k+1
  run c.x (c.P*d) (c.tap j+↑(c.P*d:Nat)) ^^ c.row (c.offset 0 (j+1)) (c.tap j)

theorem sensed (c : Clock) {x u : Word} {d k m : Nat} {b : Bool}
    (z : c.E=launch 0 x)
    (e : stamp x d=unit k*(body (b::u)+2+4*m)) :
    sample c d k=(!b) := by
  have f : c.E+d=0+2^(3*k+1)*(3+b.toNat+4*body u+2*m) := by
    rw [z,Queue.formula,Nat.pow_zero,Nat.one_mul,←stamp,e,unit,body,
      Nat.zero_add,Nat.pow_succ,Nat.mul_assoc]
    congr 1;omega
  have g := TrackSingleton.matched c _ _ _ _ f
  have h : decide ((3+b.toNat+4*body u+2*m)%2=1)=(!b) := by
    cases b
    · rw [Bool.toNat_false,decide_eq_true (by omega)];rfl
    rw [Bool.toNat_true,decide_eq_false (by omega)];rfl
  exact g.trans h

variable {p : CTS.Program} {x u : Word} {k : Nat} {b : Bool}

theorem Visit.signal (v : Visit p x k b u) (c : Clock) (z : c.E=launch 0 x) (m : Nat) :
    sample c (probe p x k m) k=(!b) := sensed c z (v.stamp m)

theorem Visit.same (v : Visit p x k b u) (c : Clock) (z : c.E=launch 0 x) (m : Nat) :
    let i := c.tap (3*k+1)
    let t := c.P*probe p x k m
    let s := c.P*probe p x k 0
    run c.x t (i+↑t)=run c.x s (i+↑s) := by
  have h := (v.signal c z m).trans (v.signal c z 0).symm
  unfold sample at h
  dsimp only at h ⊢
  cases a : c.row (c.offset 0 (3*k+1+1)) (c.tap (3*k+1)) <;> simp [a] at h <;> exact h

end Rule30.TrackStamp
