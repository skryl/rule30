import Rule30.PentaTollSwiftWakePulseResponse

/-!
Every visit supplies both types of actual write. Each witness
pulse has a growing number of repetitions in the same visit.
The detector alternates at these returns. Removing the witness
pulse in a comparison orbit switches all those later answers if
and only if the witness wrote zero.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x : Row} {c : State} (b : Bank x c)

def Run (d i : Nat) (v : Bool) :=
  ∃ t,epoch b d i≤t ∧ t<epoch b d i+2*gap i ∧
    probe (run (move x d) t) t v ∧ run (move x d) (t+1) (path (t+1))=(!v) ∧
    ∀ m,m≤i+6 →
      let u := gap i*m
      Visit b d i (t+u) ∧ b.drive i (t+u)=true ∧
      (visible x d (t+u+gap i) ↔ ¬visible x d (t+u)) ∧
      (2≤m → (compare x d t u ↔ (visible x d (t+u) ↔ v=false)))

theorem series (g : Budget c) (d i : Nat) (v : Bool) : Run b d i v := by
  obtain ⟨t,p,q,s,h⟩ := returns b g d i v
  have z := h 0 (by omega)
  simp only [Nat.mul_zero,Nat.add_zero] at z
  have a := (exact b g z.1 v).mpr ⟨z.2.1,s⟩
  have u := (early b g d i).2
  have gp : 0<gap i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  refine ⟨t,p,q,a,toggle b g z.1 v a (by omega),?_⟩
  intro m l
  obtain ⟨e,r,w⟩ := h m l
  refine ⟨e,r,w,fun l => ?_⟩
  have o := Nat.mul_le_mul_left (gap i) l
  rw [answer b g z.1 z.2.1 e r (by omega),s]

include b in
theorem recurrent (g : Budget c) (d bound : Nat) :
    (∃ t,bound≤t ∧ visible x d t) ∧ (∃ t,bound≤t ∧ ¬visible x d t) := by
  obtain ⟨t,l,_,_,r⟩ := returns b g d bound true
  have s := size b g d bound
  have p : bound+10≤(bound+10)*gap bound :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have q := (r 0 (by omega)).2.2
  simp only [Nat.mul_zero,Nat.add_zero] at q
  by_cases e : visible x d t
  · exact ⟨⟨t,by omega,e⟩,⟨t+gap bound,by omega,fun h => q.mp h e⟩⟩
  exact ⟨⟨t+gap bound,by omega,q.mpr e⟩,⟨t,by omega,e⟩⟩

def Works (x : Row) (d : Nat) :=
  (∀ bound,(∃ t,bound≤t ∧ visible x d t) ∧ (∃ t,bound≤t ∧ ¬visible x d t)) ∧
  ∃ c,∃ b : Bank x c,Budget c ∧ (∀ i v,Run b d i v) ∧
    ∀ i,∃ t u v w,Series b i t u v w ∧ Table b d i t u v w

include b in
theorem works (g : Budget c) (d : Nat) : Works x d := by
  refine ⟨recurrent b g d,c,b,g,series b g d,?_⟩
  intro i
  obtain ⟨t,u,v,w,_,_,s,p⟩ := complete b g d i
  exact ⟨t,u,v,w,s,p⟩

theorem counter {b c : Bool} (g : Third.Initial x b c) (d : Nat) : Works x d := by
  obtain ⟨bank⟩ := g.bank
  exact works bank basic.1 d

theorem launch {j s : Nat} (h : Launch x j s) (g : Budget (clock j s)) (d : Nat) :
    Works x d := by
  obtain ⟨b⟩ := Ring.bank h.growth rfl
  exact works b g d

open ZeroReturn.GrowingGate (patch ether)

theorem source (a b : Bool) (d : Nat) :
    if a || b then Works (patch a b) d else ∀ t,¬visible (patch a b) d t := by
  cases a
  · cases b
    · rw [show patch false false=ether by
        funext i
        rw [patch]
        split
        next h => rw [h];rfl
        split
        next h => rw [h];rfl
        rfl]
      exact quiet d
    have h := original false true
    exact launch (j:=8) (s:=10) ⟨patchWest false true,by decide,by decide,h.1,
      h.2.trans (by decide)⟩ basic.2 d
  have g : GrowingGate.Input (patch true b) true b := fun _ _ => rfl
  exact launch (j:=16) (s:=20) ⟨patchWest true b,by decide,by decide,GrowingGate.bypass g⟩ basic.1 d

theorem detected (a b : Bool) (d : Nat) :
    (∃ t,visible (patch a b) d t) ↔ (a || b)=true := by
  have h := source a b d
  split at h
  next l =>
    obtain ⟨t,_,p⟩ := (h.1 0).1
    exact iff_of_true ⟨t,p⟩ l
  next l => exact iff_of_false (fun ⟨t,p⟩ => h t p) l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
