import Rule30.HiddenBeaconTiming

/-!
Two independently installed inputs on the same period-26 background.
Either input alone stores a bit forever. Together they emit a front.
The first bit occupies s, the second occupies s+6, s+8, and s+10.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def gate (s : Int) (a b : Bool) :=
  let y := store true (s+10) (label b) 5
  if a then flip s y else y

theorem baseline (s i : Int) :
    (clock false (phase true 5)).testBit
      ((slot true+1+((i-(s+10)+25)%26).toNat)%26) = field s 1 25 i := by
  rw [location,field,lane,show (i-(s+10)+↑(slot true))%26=(i-s+↑(25:Nat))%26 by
    unfold slot;simp;omega]
  rfl

theorem mask : ∀ b, ∀ i : Fin 26,
    ((clock b 5).testBit i.val ^^ (clock false 5).testBit i.val) =
      (b && decide (i.val=21 ∨ i.val=23 ∨ i.val=25)) := by
  decide +kernel

theorem installed (s i : Int) (a b : Bool) :
    gate s a b i=((field s 1 25 i ^^
      (b && decide (i=s+6 ∨ i=s+8 ∨ i=s+10))) ^^ (a && decide (i=s))) := by
  have e : store true (s+10) (label b) 5 i =
      (field s 1 25 i ^^ (b && decide (i=s+6 ∨ i=s+8 ∨ i=s+10))) := by
    have g := mask b ⟨((i-(s+10)+25)%26).toNat,by omega⟩
    dsimp only at g
    rw [store,cell,baseline,label]
    split
    · simp only [g,show (((i-(s+10)+25)%26).toNat=21 ∨
        ((i-(s+10)+25)%26).toNat=23 ∨ ((i-(s+10)+25)%26).toNat=25) ↔
        i=s+6 ∨ i=s+8 ∨ i=s+10 by omega]
    · simp [show ¬(i=s+6 ∨ i=s+8 ∨ i=s+10) by omega]
  cases a <;> simp [gate,flip,e]

theorem oneStore (s : Int) (a : Bool) :
    gate s a false=store false s (label a) 1 := by
  funext i
  rw [installed]
  cases a with
  | false => rw [empty]; simp [slot,phase]
  | true => rw [written _ _ (Or.inl rfl)]; simp [slot,phase,flip]

theorem cold {a b : Bool} (s : Int) (h : (a && b)=false) (t : Nat) :
    ¬Alarm (run (gate s a b) t) := by
  cases b with
  | false => rw [oneStore]; exact silent false s (label a) 1 t
  | true =>
    have : a=false := by simpa using h
    subst a
    exact silent true (s+10) (label true) 5 t

theorem combined (s : Int) : Pulse (gate s true true) s 1 25 0x541 := by
  intro i _
  have q : ∀ n : Fin 11, (0x541:Nat).testBit n.val =
      (decide (n.val=6 ∨ n.val=8 ∨ n.val=10) ^^ decide (n.val=0)) := by
    decide +kernel
  rw [installed,Bool.true_and,Bool.true_and,Bool.xor_assoc]
  by_cases a : i<s
  · simp [a,show i≠s by omega,show ¬(i=s+6 ∨ i=s+8 ∨ i=s+10) by omega,field]
  by_cases l : i-s<11
  · have u := q ⟨(i-s).toNat,by omega⟩
    dsimp only at u
    simp only [if_neg a,u,field,show (i-s).toNat=0 ↔ i=s by omega,
      show ((i-s).toNat=6 ∨ (i-s).toNat=8 ∨ (i-s).toNat=10) ↔
        i=s+6 ∨ i=s+8 ∨ i=s+10 by omega]
  have f : (0x541:Nat).testBit (i-s).toNat=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show 0x541<2^11 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [a,show i≠s by omega,show ¬(i=s+6 ∨ i=s+8 ∨ i=s+10) by omega,field,f]

theorem emits : Valid 1 25 0x541 129 118 2 := by decide +kernel

theorem detects {s : Int} (pos : 53≤s) (a b : Bool) :
    (∃ u, Alarm (run (gate s a b) u)) ↔ (a && b)=true := by
  constructor
  · rintro ⟨u,e⟩
    cases h : a && b
    · exact False.elim (cold s h u e)
    · rfl
  · intro e
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨u,w,_⟩ := launched (combined s) (by decide) pos emits
    exact ⟨u,w⟩

end Rule30.HiddenBeacon
