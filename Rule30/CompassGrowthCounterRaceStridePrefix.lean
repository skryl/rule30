import Rule30.CompassGrowthCounterRaceStrideGrowth

/-!
The actual zero-wait visits have a unique sequence of source
instructions. Any later visit certifies the next one, including
the absence of intermediate zero-wait ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

def reader (x y t : Nat) := (watch (boot (March.physical x y)) t).reader

def decode (x y : Nat) : Nat → March.State
  | 0 => March.start x y
  | t+1 => if (reader x y t).wait.val=0 then March.single (decode x y t) else decode x y t

variable {x y t s k : Nat} {c d : March.State}

theorem Trail.marked (v : Trail x y c t) :
    25≤t ∧ (reader x y t).wait.val=0 ∧ (reader x y t).pc=c.pc := by
  induction v with
  | start => rw [reader,launch];exact ⟨by decide,rfl,rfl⟩
  | step _ _ _ g a _ ih => exact ⟨by omega,g,a⟩

private theorem before (l : t<25) : (reader x y t).wait.val≠0 := by
  rw [reader,boot,pause _ _ _ _ _ _ (by decide) (by omega)]
  dsimp [pending]
  omega

private theorem early (x y : Nat) (l : t≤25) : decode x y t=March.start x y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [decode,if_neg (before (by omega)),ih (by omega)]

private theorem through (g : (reader x y t).wait.val=0) (l : 0<k)
    (h : ∀n,0<n → n<k → (reader x y (t+n)).wait.val≠0) :
    decode x y (t+k)=March.single (decode x y t) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [←Nat.add_assoc,decode]
    by_cases e : 0<k
    · rw [if_neg (h k e (by omega))]
      exact ih e (fun n a b => h n a (by omega))
    rw [show k=0 by omega,Nat.add_zero,if_pos g]

theorem Trail.read (v : Trail x y c t) : decode x y t=c := by
  induction v with
  | start => exact early _ _ (by decide)
  | step w l _ _ _ p ih => rw [through w.marked.2.1 l p,ih]

theorem Trail.unique (v : Trail x y c t) (w : Trail x y d t) : c=d :=
  v.read.symm.trans w.read

theorem Trail.inside (v : Trail x y c t) (w : Trail x y d s) (a : t<s) :
    ∃ k,0<k ∧ k≤831 ∧ t+k≤s ∧ Trail x y (March.single c) (t+k) ∧
      ∀n,0<n → n<k → (reader x y (t+n)).wait.val≠0 := by
  induction w with
  | start => have g := v.marked.1;omega
  | @step e u k w l b m f h ih =>
    rcases Nat.lt_trichotomy t u with g|g|g
    · obtain ⟨r,i,j,p,d,a⟩ := ih g
      exact ⟨r,i,j,by omega,d,a⟩
    · subst u
      rw [v.unique w]
      exact ⟨k,l,b,Nat.le_refl _,.step w l b m f h,h⟩
    have z := h (t-u) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at z
    exact False.elim (z v.marked.2.1)

theorem Trail.cofinal (h : x<y) (t : Nat) : ∃ d s,t<s ∧ Trail x y d s :=
  ⟨_,_,(late h t).2,(returned h t).1.trail⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
