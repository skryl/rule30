import Rule30.GridFeedbackMix

/-!
Fix the entire earlier orbit. The next two untouched literal
digits can vary the new register and the new lateral input
independently while leaving the bit at site 3 unchanged. At every
positive turn, a third digit independently varies the old result.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input)
open Wire (Digits)
open Wire.Head (flip)
open Product (Same)

def Apart (w v : Digits) (a b : Nat) := ∀ j, j<a ∨ b<j → w j=v j

theorem set_side (k : Key) (s : Input) (w : Digits) (n : Nat) (b : Bool) :
    ∃ v : Digits, Apart v w (2*n) (2*n) ∧ turn k s v (n+1) 2=b := by
  by_cases h : turn k s w (n+1) 2=b
  · exact ⟨w,fun _ _ => rfl,h⟩
  have d := (first_digit k s w n).2.2.1
  refine ⟨flip w (2*n),fun j l => ?_,?_⟩
  · rw [Wire.Head.flip,if_neg (by omega)]
  exact (show ∀ a b c : Bool,a≠b → a≠c → c=b by decide) _ _ _ h d

theorem set_cell (k : Key) (s : Input) (w : Digits) (n : Nat) (a : Bool) :
    ∃ v : Digits, Apart v w (2*n+1) (2*n+1) ∧ turn k s v (n+1) 1=a := by
  by_cases h : turn k s w (n+1) 1=a
  · exact ⟨w,fun _ _ => rfl,h⟩
  have d := (second_digit k s w n).2.1
  refine ⟨flip w (2*n+1),fun j l => ?_,?_⟩
  · rw [Wire.Head.flip,if_neg (by omega)]
  exact (show ∀ a b c : Bool,a≠b → a≠c → c=b by decide) _ _ _ h d

theorem set_pair (k : Key) (s : Input) (w : Digits) (n : Nat) (a b : Bool) :
    ∃ v : Digits, Apart v w (2*n) (2*n+1) ∧
      (∀ i≤n,∀ j≥1,turn k s v i j=turn k s w i j) ∧
      turn k s v (n+1) 1=a ∧ turn k s v (n+1) 2=b ∧
      turn k s v (n+1) 3=turn k s w (n+1) 3 := by
  obtain ⟨u,p,e⟩ := set_side k s w n b
  obtain ⟨v,q,d⟩ := set_cell k s u n a
  have r : Apart v w (2*n) (2*n+1) := fun j l =>
    (q _ (by omega)).trans (p _ (by omega))
  have t : Same v w (2*n) := fun _ h => r _ (Or.inl h)
  have h : Same v u (2*n+1) := fun _ g => q _ (Or.inl g)
  refine ⟨v,r,fun i l j f => east k s i t j (by omega),d,?_,east k s (n+1) t _ (by omega)⟩
  exact (east k s (n+1) h 2 (by omega)).trans e

theorem set_old (k : Key) (s : Input) (w : Digits) {n : Nat} (h : 0<n) (c : Bool) :
    ∃ v : Digits,Apart v w (2*n-1) (2*n-1) ∧ turn k s v n 1=c := by
  by_cases d : turn k s w n 1=c
  · exact ⟨w,fun _ _ => rfl,d⟩
  refine ⟨flip w (2*n-1),fun j l => ?_,?_⟩
  · rw [Wire.Head.flip,if_neg (by omega)]
  exact (show ∀ a b c : Bool,a≠b → a≠c → c=b by decide) _ _ _ d (previous k s w h)

theorem physical (k : Key) (s : Input) (w : Digits) {n : Nat} (h : 0<n) (c b a : Bool) :
    ∃ v : Digits, Apart v w (2*n-1) (2*n+1) ∧
      (∀ j≥2,turn k s v n j=turn k s w n j) ∧ turn k s v n 1=c ∧
      turn k s v (n+1) 1=a ∧ turn k s v (n+1) 2=b ∧
      turn k s v (n+1) 3=(c ^^ left (turn k s w n)) := by
  obtain ⟨u,p,g⟩ := set_old k s w h c
  obtain ⟨v,l,r,d,e,f⟩ := set_pair k s u n a b
  have a0 : Apart v w (2*n-1) (2*n+1) := fun j k =>
    (l _ (by omega)).trans (p _ (by omega))
  have a1 : Same v w (2*n-1) := fun _ q => a0 _ (Or.inl q)
  have a2 : Same u w (2*n-1) := fun _ q => p _ (Or.inl q)
  refine ⟨v,a0,fun j k' => east k s n a1 j (by omega),
    (r n (by omega) 1 (by decide)).trans g,d,e,?_⟩
  rw [f,(runs k s u n).2.1,g,(fixed k s n a2).1]

theorem raw (k : Key) (s : Input) (w : Digits) {n : Nat} (h : 0<n) (c q r : Bool) :
    ∃ v : Digits,Apart v w (2*n-1) (2*n+1) ∧ turn k s v n 1=c ∧
      v (2*n)=q ∧ v (2*n+1)=r := by
  obtain ⟨u,p,g⟩ := set_old k s w h c
  let v : Digits := fun j => if j=2*n then q else if j=2*n+1 then r else u j
  have b : Same v u (2*n) := by
    intro i l
    simp (disch := omega) only [v,if_neg]
  refine ⟨v,fun j d => ?_,(east k s n b 1 (by omega)).trans g,?_,?_⟩
  · simp (disch := omega) only [v,if_neg]
    exact p _ (by omega)
  · simp [v]
  simp [v]

end Rule30.Grid.Feedback
