import Rule30.Quad.GliderRhythmFast
import Rule30.Quad.GliderRhythmSlow
import Rule30.Quad.GliderRhythmFlip
import Rule30.Quad.GliderRhythmTail
import Rule30.Quad.GliderDelayRun

/-!
A handover reads q on the first ray of a pulse or on the idle pair.
Two reserved cells contain 1,0. The next tick writes !q in the first
of them. That write selects one of two travel times for an otherwise
identical channel. In a separate diagnostic, substituting 1 at the
slow launch redirects the pulse onto the fast route.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler

def channel : Nat :=
  0xa365b53b4ea5111f39ab3ef18402a94ac4d80dd3ef9851235cd5e7c69b1fd40abbc3bafced21dbd2f05d25c1ea39ff3fcd61a5e63ad8565d6b4ea05f736bc18bf8f132f2da4fd3c67dbb3dc3c7cf2803677624e0fff7795c9cff0778d58b45598e6b5ddc842a84a5c0ffaad6a0e2fe23912c0ddb8ce34b20ac5c954b6a7c32862a725cfb062bcf522fb4509a14926eee1b479ebaa90f96cc15270378c9054c86f291582cf6b2520e187c16930b1dfce16a601a2d0ee8d544611a913d5792b865ecb

def block : Nat :=
  0x4d5865856ce089c1c5691c51c9d539db3b7abf51d01e0cabc2b821526ddeb86417ba84477f51f1bb99ac75f6aeba6664d3a3e3055d997c006ba1d30cb0f1f826af4e782c2cca554a31c96d8d7052136d33998ffac1fa13cde4d7c22ab6340b40d167eecfcf51dcf5cecd59cc5989a935cdfcbe1a97a9fbd5b14caef523c024cf031003b2f2930548978ec3d8fa2165ff8408a35210d1779a5e13c

def Port (x : Row) (j : Int) : Bool → Prop
  | false => Quiet x j 13 2
  | true => Has x j 20 0x7d57

def Key (x : Row) (j : Int) : Bool → Prop
  | false => Has x j 4 7 ∨ Has x j 3 3
  | true => Has x j 20 0x10aa2

def transit (q : Bool) := 1159+46*q.toNat

variable {x y : Row} {j : Int} {q : Bool}

theorem Port.bit (h : Port x j q) : x j=q := by
  cases q with
  | false =>
    have a := h 0 (by decide) 0 (by decide)
    rw [origin,Int.natCast_zero,Int.add_zero] at a
    exact a.symm.trans (by decide +kernel)
  | true =>
    have a := h 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at a
    exact a.symm

theorem Port.write (h : Port x j q) (c : Has x (j-2) 2 1) :
    frame x 1 (j-2)=(!q) ∧ frame x 1 (j-1)=true := by
  have a := c 0 (by decide)
  have b := c 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [show j-2+↑(1:Nat)=j-1 by omega] at b
  have d : x j || x (j+1) := by
    rw [Bool.or_eq_true]
    cases q with
    | false =>
      have f := h 0 (by decide) 1 (by decide)
      rw [origin] at f
      exact .inr (f.symm.trans (by decide +kernel))
    | true => exact .inl (Port.bit h)
  rw [Courier.tick,Courier.tick,show j-2+1=j-1 by omega,show j-2+2=j by omega,
    show j-1+1=j by omega,show j-1+2=j+1 by omega,←a,←b]
  constructor
  · rw [h.bit];cases q <;> rfl
  rw [localRule,d];rfl

theorem Port.key (h : Port x j q) (c : Has x (j-2) 2 1) :
    Key (frame x 1) (j-2) q := by
  cases q with
  | true =>
    have k : Has x (j-2+↑(2:Nat)) 20 0x7d57 := by rw [show j-2+↑(2:Nat)=j by omega];exact h
    exact (after (c.append k) 1 (m:=20) (by decide)).replace (Nat.le_refl _) (by decide +kernel)
  | false =>
    have a := h.write c
    have lo : Has (frame x 1) (j-2) 2 3 := by
      intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [Int.natCast_zero,Int.add_zero,a.1];rfl
      rw [show j-2+↑(1:Nat)=j-1 by omega,a.2];rfl
    have up : Has (frame x 1) (j-2+↑(2:Nat)) 2 (rail 14) := by
      rw [show j-2+↑(2:Nat)=j by omega]
      exact h 1 (by decide)
    exact .inl ((lo.append up).replace (Nat.le_refl _) (by decide +kernel))

theorem Key.change (h : Key x j true) (a : y j=true)
    (b : y (j+1)=x (j+1)) (c : y (j+2)=x (j+2)) : Key y j false := by
  right
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero,a];rfl
  · rw [Int.natCast_one,b];exact h 1 (by decide)
  rw [show j+↑(2:Nat)=j+2 by omega,c];exact h 2 (by decide)

theorem travel (h : Has x j 1548 channel) (b : Key x (j+1548) q) :
    Quiet x j 4 (transit q) ∧ Has (frame x (transit q)) j 5 23 := by
  cases q with
  | true => exact slow (h.append b)
  | false =>
    rcases b with e|e
    · exact fast (h.append e)
    exact flip (h.append e)

theorem finish (h : Has x j 1236 block) (b : Has x (j+1236) 5 23) :
    Quiet x j 5 928 ∧ Has (frame x 928) j 20 0x7d57 := tail (h.append b)

end Rule30.Quad.Glider.Rhythm
