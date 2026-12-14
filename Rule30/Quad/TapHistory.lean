import Rule30.Quad.TapInput

/-!
The integer step remains injective and extends every positive word
by 272 digits. A first alarm occurs nineteen ticks after the first
even word. Every earlier checkpoint is an equality of full rows.
-/
namespace Rule30.Quad.Tap
open Compact (Suffix Last alarm)

variable {a b m n : Nat}

theorem even (a : Nat) : done a ↔ a%2=0 := by
  rw [done,Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with e|e <;> simp [e]

theorem injective (e : next a=next b) : a=b := by
  have q := step_word (prepared a) (word a)
  have r := step_word (prepared b) (word b)
  rw [e] at q
  have z : ∀ i≥(15:Int), seed a i=seed b i := by
    apply agreement (word a) (word b) (t:=272)
    intro i hi
    rw [show i=15+↑(i-15).toNat by omega,←q,←r]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,word,z _ (by omega)]

theorem grows (h : Last a m) : Last (next a) (m+272) := by
  have v : Rightmost (seed a) (fun _ => false) (15+↑m) := by
    constructor
    · rw [←word,h.1];simp
    intro i hi
    rw [show i=15+↑(i-15).toNat by omega,←word,h.2 _ (by omega)]
  have empty (k : Nat) : run (fun _ => false) k=(fun _ => false) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih];rfl
  have e := v.after 272
  rw [empty] at e
  have w := step_word (prepared a) (word a)
  constructor
  · rw [w,show (15:Int)+↑(m+272)=15+↑m+↑(272:Nat) by omega]
    simpa using e.1
  intro i hi
  rw [w]
  exact e.2 _ (by omega)

def value (a n : Nat) := iterateSource next a n
def active (a n : Nat) := ∀ i<n, ¬done (value a i)
def date (n : Nat) := n*272+19

private theorem push (f : Nat → Nat) (a n : Nat) :
    iterateSource f a (n+1)=f (iterateSource f a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

theorem advance (a n : Nat) : value a (n+1)=next (value a n) := push _ _ _

theorem whole (ok : active a n) : run (seed a) (n*272)=seed (value a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,run_add,ih (fun i hi => ok i (by omega)),step _ (ok n (by omega)),advance]

theorem gates (ok : active a n) (t : Nat) (lt : t<272) :
    alarm.fires (run (seed a) (n*272+t)) ↔ t=19 ∧ done (value a n) := by
  rw [run_add,whole ok,event _ _ lt]

def First (a t : Nat) :=
  alarm.fires (run (seed a) t) ∧ ∀ u<t, ¬alarm.fires (run (seed a) u)

theorem first_iff (a n : Nat) :
    First a (date n) ↔ active a n ∧ done (value a n) := by
  constructor
  · rintro ⟨h,k⟩
    have ok : active a n := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi stop
        have prev : active a i := fun j hj => ih j hj (by omega)
        exact k (i*272+19) (by unfold date;omega) ((gates prev 19 (by decide)).mpr ⟨rfl,stop⟩)
    exact ⟨ok,((gates ok 19 (by decide)).mp h).2⟩
  rintro ⟨ok,halt⟩
  refine ⟨(gates ok 19 (by decide)).mpr ⟨rfl,halt⟩,?_⟩
  intro u hu hit
  unfold date at hu
  let i := u/272
  have le : i≤n := by unfold i;omega
  have d : active a i := fun j hj => ok j (by omega)
  have p := gates d (u%272) (by omega)
  rw [show i*272+u%272=u by unfold i;omega] at p
  obtain ⟨phase,evenWord⟩ := p.mp hit
  exact ok i (by unfold i;omega) evenWord

theorem first (a t : Nat) : First a t ↔ ∃ n, t=date n ∧ active a n ∧ done (value a n) := by
  constructor
  · intro p
    let n := t/272
    have ok : active a n := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi stop
        exact p.2 (date i) (by unfold date n at *;omega)
          ((first_iff _ _).mpr ⟨fun j hj => ih j hj (by omega),stop⟩).1
    have q := gates ok (t%272) (by omega)
    rw [show n*272+t%272=t by unfold n;omega] at q
    obtain ⟨phase,e⟩ := q.mp p.1
    exact ⟨n,by unfold date n;omega,ok,e⟩
  rintro ⟨n,rfl,d⟩
  exact (first_iff _ _).mpr d

end Rule30.Quad.Tap
