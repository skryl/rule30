import Rule30.TwoSixLogClock

/-!
Verify a certificate with adjacent-record checks. Each output
digit uses just three input digits and the common mode. No test
uses the represented integer or its factorization.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board)

structure Pair {m : Nat} (p : Table m) (a b : Entry m) : Prop where
  label : b.1=(select a.1 (data a.2 0) (p a.1)).1
  size : b.2.length=a.2.length+1
  local_rule : ∀ j<b.2.length, data b.2 j=
    gate (select a.1 (data a.2 0) (p a.1)).2
      (below 0 a.2 j) (data a.2 j) (data a.2 (j+1))

inductive Certificate {m : Nat} (p : Table m) (a : Entry m) : Entry m → List Nat → Prop
  | first : Certificate p a a (raw a)
  | next {b c : Entry m} {w : List Nat}
      (h : Certificate p a b w) (g : Pair p b c) : Certificate p a c (w++raw c)

def claim {m : Nat} (p : Table m) (a : Entry m) (s : Board) :=
  ∃ b, Certificate p a b (payload s (Ray.ROM.length m)) ∧ Finite.stopped p b

variable {m : Nat} {p : Table m} {s : Board} {a b : Entry m} {w : List Nat}

theorem pair (p : Table m) (a : Entry m) : Pair p a (Finite.step p a) :=
  ⟨rfl,Six.length _ _ _,fun j _ => scanned _ _ _ j⟩

theorem Pair.eq (h : Pair p a b) : b=Finite.step p a := by
  refine Prod.ext h.label ?_
  have l : b.2.length=(Finite.step p a).2.length :=
    h.size.trans (pair p a).size.symm
  apply List.ext_getElem l
  intro i g u
  have v := (h.local_rule i g).trans ((pair p a).local_rule i u).symm
  simpa only [data,List.getElem?_eq_getElem g,List.getElem?_eq_getElem u,Option.getD_some] using v

theorem Certificate.valid (g : valid a) (h : Certificate p a b w) : Log.valid b := by
  induction h with
  | first => exact g
  | next z f ih => rw [f.eq];exact ih.step _

theorem Certificate.sound (h : Certificate p a b w) :
    ∃ k, k<w.length ∧ b=iterateSource (Finite.step p) a k ∧ w=history p a k := by
  induction h with
  | first => exact ⟨0,nonempty _,rfl,rfl⟩
  | @next b c w z f ih =>
    obtain ⟨k,l,e,u⟩ := ih
    have g := nonempty c
    refine ⟨k+1,by rw [List.length_append];omega,?_,?_⟩
    · rw [next_step,←e,f.eq]
    rw [history,next_step,←e,u,f.eq]

theorem certified (p : Table m) (a : Entry m) (k : Nat) :
    Certificate p a (iterateSource (Finite.step p) a k) (history p a k) := by
  induction k with
  | zero => exact .first
  | succ k ih => rw [history,next_step];exact .next ih (pair ..)

theorem check_finite (p : Table m) (a : Entry m) (s : Board) :
    claim p a s ↔
    ∃ k<(payload s (Ray.ROM.length m)).length,
      history p a k=payload s (Ray.ROM.length m) ∧
      Finite.stopped p (iterateSource (Finite.step p) a k) := by
  constructor
  · rintro ⟨b,h,f⟩
    obtain ⟨k,l,rfl,e⟩ := h.sound
    exact ⟨k,l,e.symm,f⟩
  rintro ⟨k,_,e,f⟩
  exact ⟨_,by rw [←e];exact certified p a k,f⟩

theorem claim_sound (h : claim p a s) : Halts (Finite.step p) (Finite.stopped p) a := by
  obtain ⟨b,c,l⟩ := h
  obtain ⟨k,_,e,_⟩ := c.sound
  exact ⟨k,e ▸ l⟩

theorem claim_at (p : Table m) (c : Ray.State m) (k : Nat)
    (l : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) k)) :
    let s := install p c
    claim p (Finite.initial c) (s.after (time s k)) := by
  exact ⟨_,by rw [(orbit p c k).2.2];exact certified ..,l⟩

theorem all_ticks (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t, claim p (Finite.initial c) ((install p c).after t) := by
  rw [Finite.equivalent]
  constructor
  · rintro ⟨k,l⟩
    exact ⟨_,claim_at p c k l⟩
  rintro ⟨t,h⟩
  exact claim_sound h

end Rule30.Two.Six.Log
