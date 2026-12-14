import Rule30.ForwardDelayBell

/-!
A one-way physical sensor and three external timers suffice on
the original Queue. The timers require only fixed multiples for
waiting and finite choices of multipliers at a command. The rear
timer starts from a single dyadic scale measurement.

The growing timers still select which pulses count. This does not
produce a fixed local detector.
-/
namespace Rule30.ForwardDelay
open Rotor.Front.Pair.Compass
open Queue (code panel data)
open Pulse (Word)
open CTS (Program initial next)
open ForwardQueue (goal)

theorem ordinary (p : Program) (w : Word) {B : Nat}
    (h : Span.covers ((code p).row w) B) :
    Halts next CTS.halted (initial p w) ↔ ∃ n,
      detect p.size (data p).length B ((code p).row w) none n=true :=
  observed h none

theorem marked (p : Plan.Target) (w : Word) {B : Nat}
    (h : Span.covers ((code p.prog).row w) B) :
    Halts next p.marked (initial p.prog w) ↔ ∃ n,
      detect p.prog.size (data p.prog).length B ((code p.prog).row w)
        (some p.mark.val) n=true := by
  rw [←observed h]
  simp [Halts,goal,Plan.Target.marked,Fin.ext_iff]

/-- The initial scale can be supplied by the shape of the input.
The actual program and every current head are sampled on the orbit. -/
theorem length (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔ ∃ n,
      trial p.size (data p).length ((code p).row w) ((panel p).P*8^w.length) m n=true := by
  have h := Span.queueStart p w
  have e : beat p (Queue.limit 0 w)=(panel p).P*8^w.length := by
    rw [beat,Queue.limit,Nat.zero_add,Nat.pow_mul]
  have z := observed h m
  simp only [detect,initialScale h,e] at z
  exact z

theorem byBand (p : Program) (w : Word) (m : Option Nat) :
    Halts next (goal m) (initial p w) ↔ ∃ i n,
      enclosure ((code p).row w) (2^i) ∧
      trial p.size (data p).length ((code p).row w) (2^i) m n=true := by
  have h := Span.queueStart p w
  have z := observed h m
  simp only [detect,initialScale h] at z
  rw [z]
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨i,b⟩ := Span.speed p
    have k : beat p (Queue.limit 0 w)=2^(i+Queue.limit 0 w) := by rw [beat,b,Nat.pow_add]
    exact ⟨_,n,(enclosed _ _ _).mpr k,k ▸ e⟩
  rintro ⟨i,n,u,e⟩
  rw [←(enclosed _ _ _).mp u] at e
  exact ⟨n,e⟩

end Rule30.ForwardDelay
