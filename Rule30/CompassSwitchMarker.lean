import Rule30.CompassSwitchClock

/-!
A fixed eighteen-cell pattern records a shortened interval in
the clock. The same word reports the two zero visits, 128 ticks
apart. It cannot appear again in the ten-tick terminal schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch

def alarm : Detector :=
  ⟨-17,[false,true,true,true,false,false,false,false,true,
    true,false,true,false,true,false,true,false,true],by decide⟩

theorem alarm.iff (x : Row) :
    alarm.fires x ↔ ∀ i : Nat, i<18 → x (-17+i)=(0x2ab0e:Nat).testBit i := by
  have p : ∀ i : Fin alarm.pattern.length,
      alarm.pattern.get i=(0x2ab0e:Nat).testBit i.val := by decide +kernel
  constructor
  · intro h i hi
    exact (h ⟨i,hi⟩).trans (p ⟨i,hi⟩)
  intro h i
  exact (h _ i.isLt).trans (p i).symm

set_option maxRecDepth 8000 in
theorem seed.literal (u : Bool) (i : Nat) (h : i<18) :
    seed u (-17+i)=(0x2ab0e:Nat).testBit i := by
  have s : ∀ b : Bool, ∀ j : Fin 18,
      seed b (-17+j.val)=(0x2ab0e:Nat).testBit j.val := by decide +kernel
  exact s u ⟨i,h⟩

private def col (u : Bool) (t i : Nat) := run (seed u) t (-↑i)

private theorem motion (u : Bool) (t i : Nat) :
    col u (t+1) i=(col u t (i+1) ^^ (col u t i || col u t (i-1))) := by
  simp only [col,run,step,localRule,
    show -↑(i+1:Nat)= -(i:Int)-1 by omega]
  by_cases h : i=0
  · subst i
    simp only [Int.natCast_zero,Int.neg_zero,Int.zero_add,Nat.zero_sub]
    cases g : run (seed u) t 0 with
    | false => rw [low _ _ g]
    | true => rfl
  rw [show -(i:Int)+1= -↑(i-1:Nat) by omega]

private def Equal (u v : Bool) (t s n : Nat) := ∀ i<n, col u t i=col v s i

private theorem move (u v : Bool) (t s n : Nat) :
    Equal u v t s (n+1) ↔ clock t=clock s ∧ Equal u v (t+1) (s+1) n := by
  have first : col u t 0=col v s 0 ↔ clock t=clock s := by
    simp only [col,Int.natCast_zero,Int.neg_zero,timing]
  constructor
  · intro h
    refine ⟨first.mp (h 0 (by omega)),?_⟩
    intro i hi
    rw [motion,motion,h _ (by omega),h _ (by omega),h _ (by omega)]
  rintro ⟨h,e⟩ i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact first.mpr h
    | succ i =>
      have a := e i (by omega)
      rw [motion,motion,ih i (by omega) (by omega),
        ih (i-1) (by omega) (by omega)] at a
      exact (show ∀ x y z : Bool, (x ^^ z)=(y ^^ z) → x=y by decide) _ _ _ a

private theorem trace (u v : Bool) (t s n : Nat) :
    Equal u v t s n ↔ ∀ i<n, clock (t+i)=clock (s+i) := by
  induction n generalizing t s with
  | zero => simp [Equal]
  | succ n ih =>
    rw [move,ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      cases i with
      | zero => exact h
      | succ i =>
        rw [show t+(i+1)=t+1+i by omega,show s+(i+1)=s+1+i by omega]
        exact g i (by omega)
    intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i hi
    rw [show t+1+i=t+(i+1) by omega,show s+1+i=s+(i+1) by omega]
    exact h _ (by omega)

theorem event (u : Bool) (t : Nat) :
    alarm.fires (run (seed u) t) ↔ t=0 ∨ t=128 := by
  have e : alarm.fires (run (seed u) t) ↔ Equal u u t 0 18 := by
    rw [alarm.iff]
    constructor
    · intro h i hi
      rw [col,col,run,show -(i:Int)= -17+↑(17-i:Nat) by omega,
        h _ (by omega),seed.literal _ _ (by omega)]
    intro h i hi
    have a := h (17-i) (by omega)
    rw [col,col,run,show -↑(17-i:Nat)= -17+(i:Int) by omega,
      seed.literal _ _ hi] at a
    exact a
  rw [e,trace]
  constructor
  · intro p
    have g := p 9 (by decide)
    have h := p 17 (by decide)
    simp only [clock,show clock (0+9)=false by decide,
      show clock (0+17)=false by decide] at g h
    by_cases a : t+9≠9 ∧ (t+9<17 ∨ 137<t+9 ∨ (t+9)%10≠7) ∧
        (t+9<145 ∨ (t+9)%10≠5)
    · rw [decide_eq_true a] at g
      contradiction
    by_cases b : t+17≠9 ∧ (t+17<17 ∨ 137<t+17 ∨ (t+17)%10≠7) ∧
        (t+17<145 ∨ (t+17)%10≠5)
    · rw [decide_eq_true b] at h
      contradiction
    omega
  rintro (rfl|rfl)
  · exact fun _ _ => rfl
  intro i hi
  exact (show ∀ j : Fin 18, clock (128+j.val)=clock (0+j.val) by decide) ⟨i,hi⟩

end Rule30.Rotor.Front.Pair.Compass.Switch
