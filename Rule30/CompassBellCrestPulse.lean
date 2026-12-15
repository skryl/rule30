import Rule30.CompassBellCrestPair

/-!
A single continuously applied raw zero test through the delayed
rear address. Even on a terminal step the selected interval cannot
return twice before the next address takes effect.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Port.Signal (steps size)

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target)
include s

theorem Ready.raw {j t : Nat} (ne : steps p w j≠[]) (h : Window B d p w j t) :
    (reader B d p w).flag t=true ↔ cycle (top B p w j) ∣ cycle (base B w)+t := by
  obtain ⟨a,b⟩ := s.aimed p ne h
  have q : 0<(reader B d p w).post t := (deeper b).1
  rw [(reader B d p w).crossing q,rows]
  rw [←a]
  exact physical b _

theorem Ready.target {j t : Nat} (ne : steps p w j≠[]) (h : Window B d p w j t) :
    (reader B d p w).flag t=true ↔ t=tick B p w j ∧ last p w j := by
  rw [s.raw p ne h]
  have u := s.ages p j
  have b := major B p w j ne
  constructor
  · intro hit
    have l := Nat.le_of_dvd (Nat.add_pos_left (nonzero _) _) hit
    have q : last p w j := by
      apply Classical.byContradiction
      intro a
      have v := s.room p j ne a
      have := h.1
      omega
    have e := b.2.2.mpr q
    have g : delay d<cycle (top B p w j) := by
      have len := List.length_pos_iff.mpr ne
      have k := Port.Signal.bigger (show B+j≤rank B j (steps p w j) by unfold rank;omega)
      have r := s.small j
      rw [top,cycle,Port.Signal.period]
      omega
    have z := h.1
    unfold sent at z
    obtain ⟨m,e'⟩ := hit
    have v : m<2 := Nat.lt_of_mul_lt_mul_left (by rw [←e'];omega)
    have a := nonzero (base B w)
    have o : m=1 := by
      by_cases y : m=0
      · rw [y,Nat.mul_zero] at e';omega
      omega
    rw [o,Nat.mul_one] at e'
    exact ⟨by omega,q⟩
  rintro ⟨rfl,a⟩
  rw [u,b.2.2.mpr a];exact Nat.dvd_refl _

theorem Ready.rawOpening (j : Nat) (ne : steps p w j≠[]) :
    (reader B d p w).flag (tick B p w j)=true ↔ last p w j := by
  have h : Window B d p w j (tick B p w j) :=
    ⟨Nat.le_add_right _ _,fun i hi => s.ordered p hi⟩
  simp only [s.target p ne h,true_and]

theorem Ready.noPulse (a : ∀ i, steps p w i≠[]) (b : ∀ i, ¬last p w i) (t : Nat) :
    (reader B d p w).flag t=false := by
  obtain ⟨j,h⟩ := s.window p t
  rw [←Bool.not_eq_true,s.target p (a j) h]
  exact fun e => b j e.2

theorem Ready.firstPulse (j : Nat) (a : ∀ i≤j, steps p w i≠[])
    (b : ∀ i<j, ¬last p w i) (f : last p w j) :
    (reader B d p w).flag (tick B p w j)=true ∧
      ∀ t<tick B p w j, (reader B d p w).flag t=false := by
  refine ⟨(s.rawOpening p j (a j (Nat.le_refl _))).mpr f,?_⟩
  intro t l
  obtain ⟨i,h⟩ := s.window p t
  have y : i≤j := by
    by_cases r : j<i
    · have e := h.2 _ r
      unfold sent at e
      omega
    omega
  rw [←Bool.not_eq_true,s.target p (a i y) h]
  rintro ⟨rfl,g⟩
  exact b i (by by_cases e : i=j; · rw [e] at l;omega
                omega) g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
