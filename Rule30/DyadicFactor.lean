import Rule30.DyadicRead

/-!
The orbit closure in the moving frame has one configuration for
each infinite assignment of the sampled bits. Both directions of
this correspondence are determined on finite windows. The next
Rule 30 checkpoint applies a triangular Boolean update to the bits.
-/
namespace Rule30.Dyadic.Tower
open Diagonal.Packets
open Ground (right)

variable (c : Tower)

/-- Agreement with a checkpoint on every sufficiently long right
half-line. All checkpoints already agree beyond the top ray. -/
def Limit (r : Row) := ∀ n, ∃ m, Above r (c.state m) (c.loc n)

def approx (u : Bits) (n : Nat) := c.state (c.sequence.dial u n)

theorem agrees (u : Bits) (m n : Nat) (le : n≤m) :
    Above (c.approx u m) (c.approx u n) (c.loc n) := by
  have h : Same n (c.sequence.read (c.sequence.dial u m)) u :=
    fun i hi => c.sequence.sees _ _ i (by omega)
  have a := c.sequence.congruent h
  rw [c.sequence.residue] at a
  rw [approx,approx,← a]
  exact c.mod_phase _ _

def decode (u : Bits) : Row := fun j => c.approx u (c.loc 0-j+1).toNat j

theorem decoded (u : Bits) (n : Nat) : Above (c.decode u) (c.approx u n) (c.loc n) := by
  intro j hj
  let k := (c.loc 0-j+1).toNat
  have lt : c.loc k<j := by have := c.bound k;unfold k at *;omega
  exact (c.agrees u (k+n) k (by omega) j lt).symm.trans
    (c.agrees u (k+n) n (by omega) j hj)

theorem finite_window {u v : Bits} {n : Nat} (h : Same n u v) :
    Above (c.decode u) (c.decode v) (c.loc n) := by
  intro j hj
  rw [c.decoded _ n j hj,c.decoded v n j hj,approx,approx,c.sequence.congruent h]

theorem available (u : Bits) : c.Limit (c.decode u) :=
  fun n => ⟨_,c.decoded _ n⟩

theorem independent (u : Bits) : c.digits (c.decode u)=u := by
  funext i
  rw [digits,c.decoded u (i+1) _ (c.falls i)]
  exact c.sequence.sees _ _ i (by omega)

theorem checkpoint (m : Nat) : c.Limit (c.state m) :=
  fun _ => ⟨m,fun _ _ => rfl⟩

theorem closed {r : Row} (h : c.Limit r) : c.Limit (right r c.stride) := by
  intro n
  obtain ⟨m,a⟩ := h n
  refine ⟨m+1,?_⟩
  rw [← c.step,Nat.mul_one]
  exact a.future _

theorem recover {r : Row} (h : c.Limit r) : c.decode (c.digits r)=r := by
  funext j
  let n := (c.loc 0-j+1).toNat
  have lt : c.loc n<j := by have := c.bound n;unfold n at *;omega
  obtain ⟨m,a⟩ := h n
  have e : Same n (c.digits r) (c.sequence.read m) := fun _ hi => a _ (c.order hi)
  rw [c.decoded _ n j lt,approx,c.sequence.congruent e,c.sequence.residue]
  exact ((c.mod_phase m n j lt).symm.trans (a j lt).symm)

/-- The toggle of bit n depends on bits 0 through n−1. -/
def trigger (u : Bits) (n : Nat) :=
  right (c.approx u n) c.stride (c.loc n) ^^ c.approx u n (c.loc n)

def advance (u : Bits) : Bits := fun n => u n ^^ c.trigger u n

theorem control {u v : Bits} {n : Nat} (e : Same n u v) :
    c.trigger u n=c.trigger v n := by
  rw [trigger,trigger,approx,approx,c.sequence.congruent e]

theorem action (u : Bits) :
    c.digits (right (c.decode u) c.stride)=c.advance u := by
  funext n
  have e := congrFun (c.independent u) n
  change c.decode u (c.loc n)=u n at e
  rw [digits,advance,trigger,← (c.decoded u n).drive c.stride,e]
  simp [Bool.xor_comm,Bool.xor_assoc,Bool.xor_left_comm]

theorem conjugate (u : Bits) :
    right (c.decode u) c.stride=c.decode (c.advance u) := by
  rw [← c.action]
  exact (c.recover (c.closed (c.available u))).symm

theorem ordinary (m : Nat) : c.sequence.read (m+1)=c.advance (c.sequence.read m) := by
  have h := c.action (c.digits (c.state m))
  rw [c.recover (c.checkpoint m)] at h
  rw [show right (c.state m) c.stride=c.state (m+1) by rw [← c.step,Nat.mul_one]] at h
  exact h

theorem toggle (m i : Nat) :
    c.trigger (c.sequence.read m) i=(c.sequence.read m i ^^ c.sequence.read (m+1) i) := by
  rw [c.ordinary,advance];simp

end Rule30.Dyadic.Tower
