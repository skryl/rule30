import Rule30.WatchHeadSieveBridge

/-! Three finite input prefixes distinguish a rejected first flag
followed by restoration, a trip that qualifies, and a trip rejected
by its last site. Bits beyond each prefix are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched (Match)

private def trim (y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if y.testBit k then k+1 else k

private theorem shrink {x y k : Nat} (h : Match x y k) (b : Bool) :
    Match (Watched.tick b x) (Watched.tick b y) (trim y k) := by
  cases k with
  | zero => intro i hi;change i<0 at hi;omega
  | succ k =>
    rw [trim]
    split
    · rename_i e
      intro j l
      by_cases a : j<k
      · exact h.tick b j a
      have p := h k (by omega)
      rw [show j=k by omega]
      cases k with
      | zero => rw [Watched.tick_zero,Watched.tick_zero,p,e];simp [localRule]
      | succ k => rw [Watched.tick_next,Watched.tick_next,p,e,h k (by omega)];simp [localRule]
    exact h.tick b

private def width (v k : Nat) : Nat → Nat
  | 0 => k
  | t+1 => trim (upper v t) (width v k t)

private theorem keeps {u v k : Nat} (h : Match u v k) (t : Nat) :
    Match (upper u t) (upper v t) (width v k t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact shrink ih _

private def remaining (v k : Nat) := width (below v) (k+2) 20
private def width2 (v k t : Nat) := width (nextWord v) (remaining v k) t

private theorem window {u v k : Nat} (h : u%2^k=v) (t : Nat) :
    Match (upper (nextWord u) t) (upper (nextWord v) t) (width2 v k t) := by
  have q : below u%2^(k+2)=below v := by
    have b := Nat.mod_lt u (Nat.two_pow_pos k)
    have r := Nat.mod_add_div u (2^k)
    rw [below,below,Nat.pow_add,Nat.mul_comm (2^k),show 2^2=4 by rfl,
      show 2+4*u=2+4*v+4*2^k*(u/2^k) by rw [Nat.mul_assoc];omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  exact keeps (keeps (Watched.Match.same q) 20) t

private theorem agrees {u v k : Nat} (h : u%2^k=v) (a : 0<width2 v k 15) :
    gate (nextWord u)=gate (nextWord v) := window h 15 0 a

private theorem payload {u v k : Nat} (h : u%2^k=v) (a : 7≤width2 v k 16) :
    upper (nextWord u) 16%128=upper (nextWord v) 16%128 :=
  ((window h 16).restrict a).clip

theorem returns {u : Nat} (h : u%2^29=0x6b456d9) :
    active u=true ∧ gate (nextWord u)=false ∧ ready (afterTwo u) := by
  have a : 6≤width2 0x6b456d9 29 20 := by decide +kernel
  have e : update (nextWord u)%64=update (nextWord 0x6b456d9)%64 :=
    ((window h 20).restrict a).clip
  rw [show update (nextWord 0x6b456d9)%64=26 by decide +kernel] at e
  refine ⟨by rw [active,decide_eq_true_eq];omega,?_,?_⟩
  · rw [agrees h (by decide +kernel)];decide +kernel
  have q : afterTwo u%2^32=pack 6 := by
    change (0x2bf1de4+2^26*update (nextWord u))%2^32=0xabf1de4+2^28*6
    omega
  rw [ready,valid,show afterTwo u%2^28=core by unfold pack core at *;omega,
    show afterTwo u/2^28%16=6 by unfold pack core at q;omega]
  decide

theorem passes {u : Nat} (h : u%2^24=0xfb16d9) :
    active u=true ∧ gate (nextWord u)=true ∧ upper (nextWord u) 16%128=1 := by
  rw [agrees h (by decide +kernel),payload h (by decide +kernel)]
  exact ⟨by rw [active,decide_eq_true_eq];omega,by decide +kernel⟩

theorem denied {u : Nat} (h : u%2^19=0x19fd9) :
    active u=true ∧ gate (nextWord u)=true ∧ upper (nextWord u) 16%128=65 := by
  rw [agrees h (by decide +kernel),payload h (by decide +kernel)]
  exact ⟨by rw [active,decide_eq_true_eq];omega,by decide +kernel⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
