import Rule30.WatchHeadCanalUnisonPhaseWidth

/-! Even a single positive decision somewhere on the moving
orbit is impossible under common time translations and a fixed
finite phase input. The controller may depend on tape width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock)
namespace Phase

variable {n : Nat} {s : Nat → Fin n} {δ : Nat → Fin n → Bool → Fin n}
    {m d : Nat} {u v : Word}

theorem replay (w : Witness s δ m d u v) (q : Clock) :
    ∃r,r%m=0 ∧ ∀t,
      movie (start (input u) q).x t=movie (start (input v) q).x (r+t) := by
  let a := startAge u
  let b := startAge v
  have l : b≤a := w.order
  have e : a%m=b%m := w.congruent
  have z : a-b=m*(a/m-b/m) := by
    have p := Nat.mod_add_div a m
    have h := Nat.mod_add_div b m
    rw [Nat.mul_sub]
    omega
  refine ⟨q.P*(a-b),?_,?_⟩
  · rw [z,Nat.mul_left_comm]
    simp
  have h : lag q u=lag q v+q.P*(a-b) := by
    change q.P*a=q.P*b+_
    rw [←Nat.mul_add,Nat.add_sub_of_le l]
  intro t
  funext i j
  rw [viewed,viewed,h,Nat.add_assoc (lag q v)]

def occurs (s : Nat → Fin n) (δ : Nat → Fin n → Bool → Fin n)
    (pick : Nat → Fin n → Clock) (m : Nat)
    (accept : Nat → Fin n → Nat → Movie → Prop) (u : Word) :=
  let a := classify s δ u
  let x := (start (input u) (pick u.length a)).x
  ∃t,accept u.length a (t%m) (movie x t)

theorem duplicate (w : Witness s δ m d u v) (pick : Nat → Fin n → Clock)
    (accept : Nat → Fin n → Nat → Movie → Prop) :
    occurs s δ pick m accept u → occurs s δ pick m accept v := by
  dsimp only [occurs]
  rw [←w.equal,←w.mode]
  obtain ⟨r,e,h⟩ := replay w (pick u.length (classify s δ u))
  rintro ⟨t,a⟩
  exact ⟨r+t,by rw [←h,Nat.add_mod,e,Nat.zero_add,Nat.mod_mod];exact a⟩

theorem barrier (s : Nat → Fin n) (δ : Nat → Fin n → Bool → Fin n)
    (pick : Nat → Fin n → Clock) (m d : Nat) (g : 0<m)
    (accept : Nat → Fin n → Nat → Movie → Prop) :
    ¬∀u : Word,d≤u.length → (occurs s δ pick m accept u ↔ stops u) := by
  intro correct
  obtain ⟨a,b,w⟩ := equalWidth s δ m d g
  have l := w.long
  exact w.live ((correct b (w.equal ▸ l)).mp (duplicate w pick accept
    ((correct a l).mpr w.halt)))

def recurring (s : Nat → Fin n) (δ : Nat → Fin n → Bool → Fin n)
    (pick : Nat → Fin n → Clock) (m : Nat)
    (accept : Nat → Fin n → Nat → Movie → Prop) (u : Word) :=
  let a := classify s δ u
  let x := (start (input u) (pick u.length a)).x
  ∀T,∃t,T≤t ∧ accept u.length a (t%m) (movie x t)

theorem repeats (w : Witness s δ m d u v) (pick : Nat → Fin n → Clock)
    (accept : Nat → Fin n → Nat → Movie → Prop) :
    recurring s δ pick m accept u → recurring s δ pick m accept v := by
  dsimp only [recurring]
  rw [←w.equal,←w.mode]
  obtain ⟨r,e,h⟩ := replay w (pick u.length (classify s δ u))
  intro pos T
  obtain ⟨t,l,a⟩ := pos T
  exact ⟨r+t,by omega,by rw [←h,Nat.add_mod,e,Nat.zero_add,Nat.mod_mod];exact a⟩

theorem lateBarrier (s : Nat → Fin n) (δ : Nat → Fin n → Bool → Fin n)
    (pick : Nat → Fin n → Clock) (m d : Nat) (g : 0<m)
    (accept : Nat → Fin n → Nat → Movie → Prop) :
    ¬∀u : Word,d≤u.length → (recurring s δ pick m accept u ↔ stops u) := by
  intro correct
  obtain ⟨a,b,w⟩ := equalWidth s δ m d g
  have l := w.long
  exact w.live ((correct b (w.equal ▸ l)).mp (repeats w pick accept
    ((correct a l).mpr w.halt)))

end Phase
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
