import Rule30.FlareForestSimulation

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

/-- The alternating section ends at the first pair of equal
neighbors in the moving frame, reading west from the final high. -/
def tip (p : Program) (w : Word) (t : Nat) := endAt p w.length+↑t
def over (p : Program) (w : Word) (t d : Nat) :=
  run (row p w) t (tip p w t-↑d)

variable {p : Program} {w v : Word} {d j t u : Nat}

theorem reach (p : Program) (w : Word) (t : Nat) :
    Rightmost (run (row p w) t) Intercept.Dock.void (tip p w t) := by
  have z : run Intercept.Dock.void t=Intercept.Dock.void := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  simpa only [z,tip] using (rightmost p w).after t

theorem leading (p : Program) (w : Word) (t : Nat) :
    over p w t 0=true := by
  rw [over,Int.natCast_zero,Int.sub_zero]
  simpa [Intercept.Dock.void] using (reach p w t).1

theorem startStamp (p : Program) (l : 0<d) (h : d≤w.length+2) :
    over p w 0 d=stamp w.length d := by
  rw [over,tip,run,Int.natCast_zero,Int.add_zero]
  have b : last p w.length+20+↑w.length≤endAt p w.length-↑d := by unfold endAt;omega
  have f : ∀ i<w.length,endAt p w.length-↑d≠pin p w.length i := by
    intro i u
    have := west p u
    rw [pin];split <;> omega
  rw [off f,field,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show (endAt p w.length-(endAt p w.length-↑d)).toNat=d by omega]

theorem edgeStep (p : Program) (w : Word) (t d : Nat) :
    over p w (t+1) (d+2)=localRule (over p w t (d+2)) (over p w t (d+1))
      (over p w t d) := by
  simp only [over,run,Rule30.step,tip]
  congr 2 <;> omega

theorem firstStep (p : Program) (w : Word) (t : Nat) :
    over p w (t+1) 1=(!over p w t 1) := by
  rw [over,run,Rule30.step,show tip p w (t+1)-↑(1:Nat)=tip p w t by unfold tip;omega]
  have g := leading p w t
  rw [over,Int.natCast_zero,Int.sub_zero] at g
  rw [localRule,g,Bool.true_or,Bool.xor_true];rfl

theorem visible (p : Program) (w : Word) (t : Nat) :
    ∀ d,0<d → d≤w.length+2 →
      over p w t d=(stamp w.length d ^^ decide (t%2=1)) := by
  induction t with
  | zero =>
    intro i u b
    rw [startStamp _ u b];simp
  | succ t ih =>
    intro i u b
    have q : decide ((t+1)%2=1)=(!decide (t%2=1)) := by
      by_cases h : t%2=1
      · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
      rw [decide_eq_false h,decide_eq_true (by omega)];rfl
    rw [q,Bool.xor_not]
    match i with
    | 0 => omega
    | 1 => rw [firstStep,ih 1 u b]
    | d+2 =>
      have z : (over p w t (d+1) || over p w t d)=true := by
        by_cases r : d=0
        · rw [r,leading,Bool.or_true]
        rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),
          stamp,stamp,decide_eq_false (by omega : d+1≠w.length+2),
          decide_eq_false (by omega : d≠w.length+2)]
        by_cases a : d%2=1
        · rw [decide_eq_true a,decide_eq_false (by omega : ¬(d+1)%2=1)]
          cases (decide (t%2=1)) <;> rfl
        rw [decide_eq_false a,decide_eq_true (by omega : (d+1)%2=1)]
        cases (decide (t%2=1)) <;> rfl
      rw [edgeStep,localRule,z,Bool.xor_true,ih _ u b]

theorem delimiter (p : Program) (w : Word) (t : Nat) (l : j≤w.length) :
    over p w t (j+1)=over p w t (j+2) ↔ j=w.length := by
  rw [visible _ _ _ _ (by omega) (by omega),visible _ _ _ _ (by omega) (by omega),
    Bool.xor_left_inj,stamp,stamp,decide_eq_false (by omega : j+1≠w.length+2)]
  have h : decide ((j+2)%2=1)=(!decide ((j+1)%2=1)) := by
    by_cases b : (j+1)%2=1
    · rw [decide_eq_true b,decide_eq_false (by omega)];rfl
    rw [decide_eq_false b,decide_eq_true (by omega)];rfl
  rw [h]
  by_cases b : j=w.length
  · rw [decide_eq_true (by omega : j+2=w.length+2)]
    simp [b]
  rw [decide_eq_false (by omega : j+2≠w.length+2)]
  simp [b]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
