import Rule30.ForwardEdgePort

/-!
Only a fixed number of clearance pulses is used at a single port.
The numerical strobe labels below index a proof of the run. A
physical implementation just advances the zero meter and counts
its positive reports up to the requested finite count.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardLocal (now)

def Next (d : Nat) (z : Port) (u v : Nat) :=
  u<v ∧ mark d z v ∧ ∀ i, u<i → i<v → ¬mark d z i

inductive Pulse (d : Nat) (z : Port) : Nat → Nat → Prop
  | first {v} : Next d z 0 v → Pulse d z 0 v
  | more {u v n} : Pulse d z n u → Next d z u v → Pulse d z (n+1) v

def Signal (d : Nat) (z : Port) (n t : Nat) :=
  ∃ u, Pulse d z n u ∧ now d z.pose+budget d u=t

variable {d j T O u v t s n : Nat} {p : Program} {z : Port}

theorem Next.unique (h : Next d z u v) (g : Next d z u t) : v=t := by
  by_cases e : v<t
  · exact False.elim (g.2.2 _ h.1 e h.2.1)
  by_cases e : t<v
  · exact False.elim (h.2.2 _ g.1 e g.2.1)
  omega

theorem Pulse.unique (h : Pulse d z n v) (g : Pulse d z n t) : v=t := by
  induction h generalizing t with
  | first f => cases g with | first a => exact f.unique a
  | more _ f ih =>
    cases g with
    | more a b =>
      obtain rfl := ih a
      exact f.unique b

theorem Signal.unique (h : Signal d z n s) (g : Signal d z n t) : s=t := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := g
  rw [a.unique b]

theorem At.pulse (f : At p O z j T) (n : Nat) :
    Pulse (data p).length z n ((2*n+1)*2^j) := by
  have h := Nat.two_pow_pos j
  induction n with
  | zero =>
    apply Pulse.first
    refine ⟨by omega,(f.pulses _).mpr ⟨0,rfl⟩,?_⟩
    intro i _ k a
    obtain ⟨m,rfl⟩ := (f.pulses i).mp a
    have := Nat.mul_le_mul_right (2^j) (show 1≤2*m+1 by omega)
    omega
  | succ n ih =>
    apply Pulse.more ih
    refine ⟨Nat.mul_lt_mul_of_pos_right (by omega) h,
      (f.pulses _).mpr ⟨n+1,rfl⟩,?_⟩
    intro i l r a
    obtain ⟨m,rfl⟩ := (f.pulses i).mp a
    by_cases b : m≤n
    · have := Nat.mul_le_mul_right (2^j) (show 2*m+1≤2*n+1 by omega)
      omega
    have := Nat.mul_le_mul_right (2^j) (show 2*(n+1)+1≤2*m+1 by omega)
    omega

theorem At.signal (f : At p O z j T) (n : Nat) {U : Nat}
    (e : T+(2*n+1)*2^j=U) :
    ∃ t, Signal (data p).length z n t ∧
      budget (data p).length O+t=budget (data p).length U+z.pose.lag := by
  refine ⟨_,⟨_,f.pulse n,rfl⟩,?_⟩
  rw [←Nat.add_assoc,ForwardLocal.total,f.date,←e,ForwardDuet.times]
  omega

end Rule30.ForwardEdge
