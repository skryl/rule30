import Rule30.TrackLyricEpoch
import Rule30.CompassQueueEncoding

/-! The unedited Queue, for every fixed cyclic tag program.
A long common input prefix makes even early clips indistinguishable.
At later dates each input sees the same set of clips in each dyadic
epoch. Absolute time within an epoch is unavailable to the observer. -/
namespace Rule30.TrackLyric.Epoch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1200

variable (p : CTS.Program) {g : Nat → Int}

theorem east : ∀j,Queue.stop p<j → (Queue.panel p).e.seed j=false := HeadSplit.above _ _

theorem late (h : slow g) (w : Nat) :
    ∃N : Nat,∀(u v : Word) (t : Nat),N≤t.log2 → ∃s : Nat,s.log2=t.log2 ∧
      scene g w ((Queue.code p).row u) t=scene g w ((Queue.code p).row v) s := by
  obtain ⟨N,k⟩ := h (Queue.stop p+w)
  refine ⟨N+1,fun u v t l => ?_⟩
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  have a := k t.log2 (by omega)
  exact slide (east p) g w _ _ t t.log2 rfl (by omega) (by omega)

theorem earlyBound (f : Nat → Int) (n : Nat) :
    ∃m : Nat,1≤m ∧ ∀i,i<n → f i<m := by
  induction n with
  | zero => exact ⟨1,by decide,fun i e => by omega⟩
  | succ n ih =>
    obtain ⟨m,l,y⟩ := ih
    refine ⟨m+(f n).toNat+1,by omega,fun i e => ?_⟩
    by_cases z : i=n
    · subst i;omega
    have := y i (by omega)
    omega

theorem extra {z u : Word} (l : 1≤z.length) (a : z <+: u) :
    ∃i,Queue.stamp p u=Queue.stamp p z+2^(2*z.length+1)*i := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨d,e⟩ := Nat.pow_dvd_pow 2 (show 2*z.length+1≤3*z.length by omega)
  refine ⟨(Queue.panel p).P*(d*Queue.body v),?_⟩
  rw [Queue.stamp,Queue.stamp,Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Queue.append,e,Nat.mul_assoc,show Queue.body z+2^(2*z.length+1)*(d*Queue.body v)+1=
      Queue.body z+1+2^(2*z.length+1)*(d*Queue.body v) by omega,
    Nat.mul_add,Nat.mul_left_comm (Queue.panel p).P (2^_)]
  omega

theorem initial (w : Nat) {z u v : Word} (l : 1≤z.length) (a : z <+: u) (c : z <+: v)
    (t : Nat) (bound : Queue.stop p+g t.log2+w<↑(3*z.length:Nat)) :
    scene g w ((Queue.code p).row u) t=scene g w ((Queue.code p).row v) t := by
  obtain ⟨i,b⟩ := extra p l a
  obtain ⟨j,d⟩ := extra p l c
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  exact copies (Three.blank (east p) z.length) g w _ _ rfl bound ⟨j,i,by rw [b,d];omega⟩

theorem transfers (h : slow g) (w : Nat) :
    ∃M : Nat,∀(z u v : Word),M≤z.length → z <+: u → z <+: v → ∀t : Nat,
      ∃s : Nat,s.log2=t.log2 ∧
        scene g w ((Queue.code p).row u) t=scene g w ((Queue.code p).row v) s := by
  obtain ⟨N,d⟩ := late p h w
  obtain ⟨M,b,r⟩ := earlyBound (fun i => Queue.stop p+g i+w) N
  refine ⟨M,fun z u v l a c t => ?_⟩
  by_cases e : N≤t.log2
  · exact d u v t e
  have y : Queue.stop p+g t.log2+w<M := r t.log2 (by omega)
  exact ⟨t,rfl,initial p w (by omega) a c t (by omega)⟩

def sees (g : Nat → Int) (w : Nat) (test : Nat → (Nat → Nat → Bool) → Prop) (x : Row) :=
  ∃t : Nat,test t.log2 (scene g w x t)

/-- Even a predicate of the epoch number and an unlimited east-moving
wedge is determined by finitely many initial tape symbols. -/
theorem finite (h : slow g) (w : Nat) :
    ∃M : Nat,∀(z u v : Word),M≤z.length → z <+: u → z <+: v →
      ∀test,sees g w test ((Queue.code p).row u) ↔ sees g w test ((Queue.code p).row v) := by
  obtain ⟨M,hM⟩ := transfers p h w
  refine ⟨M,fun z u v l a c test => ?_⟩
  constructor
  · rintro ⟨t,r⟩
    obtain ⟨s,d,b⟩ := hM z u v l a c t
    exact ⟨s,by rw [d,←b];exact r⟩
  rintro ⟨t,r⟩
  obtain ⟨s,d,b⟩ := hM z v u l c a t
  exact ⟨s,by rw [d,←b];exact r⟩

end Rule30.TrackLyric.Epoch
