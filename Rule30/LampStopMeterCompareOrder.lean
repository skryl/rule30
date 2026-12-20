import Rule30.LampStopMeterCompareAlarm

/-!
Unsigned comparison with an explicit finite width. All operands have
the same fixed zero extension. The number is computed here only to
state the specification. Neither installation nor detection uses it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Compare
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

namespace Unsigned

def number (p : Bits) : Nat → Nat
  | 0 => 0
  | n+1 => 2*number p n+(p n).toNat

def Padded (p : Bits) (n : Nat) := ∀j,n≤j → p j=false

theorem commonNumber (e : ∀j<k,p j=q j) : number p k=number q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [number,number,ih (fun j l => e _ (by omega)),e k (by omega)]

theorem smaller (h : Mismatch p q k) (a : p k=false) (l : k<n) :
    number p n<number q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [number,number]
    by_cases e : n=k
    · subst n
      rw [commonNumber h.2,a]
      have f := h.1
      rw [a] at f
      cases b : q k
      · exact False.elim (f b.symm)
      simp
    have g := ih (by omega)
    cases p n <;> cases q n <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem reverse (h : Mismatch p q k) : Mismatch q p k :=
  ⟨Ne.symm h.1,fun j e => (h.2 j e).symm⟩

theorem inside (a : Padded p n) (b : Padded q n) (e : Mismatch p q k) : k<n := by
  exact Nat.lt_of_not_ge (fun l => e.1 ((a _ l).trans (b _ l).symm))

theorem order (a : Padded p n) (b : Padded q n) (e : Mismatch p q k) :
    (p k=false ∧ number p n<number q n) ∨ (p k=true ∧ number q n<number p n) := by
  have l := inside a b e
  cases h : p k
  · exact Or.inl ⟨rfl,smaller e h l⟩
  have f : q k=false := by
    cases d : q k
    · rfl
    exact False.elim (e.1 (h.trans d.symm))
  exact Or.inr ⟨rfl,smaller (reverse e) f l⟩

theorem less (a : Padded p n) (b : Padded q n) :
    (∃t,First (board p q) t false) ↔ number p n<number q n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,e,_,g⟩ := (firstWord _ _ _ _).mp h
    exact smaller e g.symm (inside a b e)
  intro l
  have z : p≠q := by intro h;rw [h] at l;omega
  obtain ⟨k,e⟩ := mismatch _ _ z
  rcases order a b e with ⟨h,_⟩|⟨_,g⟩
  · exact ⟨_,h ▸ report e⟩
  omega

theorem greater (a : Padded p n) (b : Padded q n) :
    (∃t,First (board p q) t true) ↔ number q n<number p n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,e,_,g⟩ := (firstWord _ _ _ _).mp h
    rcases order a b e with ⟨f,_⟩|⟨_,l⟩
    · exact False.elim (Bool.noConfusion (g.trans f))
    exact l
  intro l
  have z : p≠q := by intro h;rw [h] at l;omega
  obtain ⟨k,e⟩ := mismatch _ _ z
  rcases order a b e with ⟨_,g⟩|⟨h,_⟩
  · omega
  exact ⟨_,h ▸ report e⟩

theorem equal (a : Padded p n) (b : Padded q n) :
    (∀t c,¬Signal (board p q) t c) ↔ number p n=number q n := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy (number p n) (number q n) with l|f|g
    · obtain ⟨t,r⟩ := (less a b).mpr l
      exact False.elim (h t _ r.1)
    · exact f
    obtain ⟨t,r⟩ := (greater a b).mpr g
    exact False.elim (h t _ r.1)
  intro f t c h
  obtain ⟨k,e⟩ := mismatch _ _ ((different p q).mp ⟨t,c,h⟩)
  rcases order a b e with ⟨_,g⟩|⟨_,g⟩ <;> omega

theorem bound (a : Padded p n) (b : Padded q n) (h : First (board p q) i c) :
    i+7≤112+120*(n-1) := by
  obtain ⟨k,e,g,_⟩ := (firstWord _ _ _ _).mp h
  have l := inside a b e
  unfold date at g
  cases hp : p k <;> rw [hp] at g <;> simp only [Bool.toNat_true, Bool.toNat_false] at g <;> omega

end Unsigned

end Field.Machine.Finite.Beacon.Compare

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
