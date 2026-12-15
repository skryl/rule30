import Rule30.TwoSixValveLearnOptimal

/-!
The arbitrary-restart bound also applies to variable-length
private bit strings. A fixed-width optimum uses every possible
bit string at a single common observation time.
-/
namespace Rule30.Two.Six.Valve.Learn.Lower

def number (x : List Bool) := 2^x.length+value x-1

theorem number_lt (x : List Bool) {w : Nat} (l : x.length<w) :
    number x<2^w-1 := by
  have a := Nat.pow_le_pow_right (show 0<2 by decide) (show x.length+1≤w by omega)
  have b := bound x
  rw [Nat.pow_succ] at a
  unfold number
  omega

theorem ordered (x y : List Bool) (l : x.length<y.length) : number x<number y := by
  have := number_lt x l
  unfold number at *
  omega

theorem numbered {x y : List Bool} (h : number x=number y) : x=y := by
  rcases Nat.lt_trichotomy x.length y.length with e|e|e
  · have := ordered _ _ e;omega
  · apply value_injective e
    unfold number at h
    rw [e] at h
    have := Nat.two_pow_pos y.length;omega
  have := ordered _ _ e;omega

variable {B w : Nat} {d : Device (List Bool)}

theorem variable_width (h : Exact d (2^w) B) :
    ∃ i, i<2^w ∧ w≤(snap d (2^w) B i).length := by
  apply Classical.byContradiction
  intro bad
  have l (i : Nat) (e : i<2^w) : number (snap d (2^w) B i)<2^w-1 :=
    number_lt _ (Nat.lt_of_not_ge (fun x => bad ⟨i,e,x⟩))
  have p : 0<2^w-1 := by have := l 0 (Nat.two_pow_pos _);omega
  let code := fun xs => (⟨number xs%(2^w-1),Nat.mod_lt _ p⟩ : Fin (2^w-1))
  have z : 2^w≤2^w-1 := by
    apply minimum h code
    intro i j e f y
    apply numbered
    have t := congrArg Fin.val y
    simpa only [code,Nat.mod_eq_of_lt (l _ e),Nat.mod_eq_of_lt (l _ f)] using t
  omega

def skipOne (r v : Nat) := if v<r then v else v-1

theorem full (h : Exact d (2^w) B) (e : ∀ i, i<2^w → (snap d (2^w) B i).length=w)
    (x : List Bool) (l : x.length=w) : ∃ i, i<2^w ∧ snap d (2^w) B i=x := by
  apply Classical.byContradiction
  intro bad
  let v := fun i => value (snap d (2^w) B i)
  have a (i : Nat) (g : i<2^w) : v i≠value x :=
    fun t => bad ⟨i,g,value_injective ((e i g).trans l.symm) t⟩
  have b (i : Nat) (g : i<2^w) : skipOne (value x) (v i)<2^w-1 := by
    have p : v i<2^w := by
      have y := bound (snap d (2^w) B i)
      rw [e _ g] at y
      exact y
    have u := bound x
    rw [l] at u
    have := a i g
    unfold skipOne
    split <;> omega
  have p : 0<2^w-1 := by have := b 0 (Nat.two_pow_pos _);omega
  let code := fun ys => (⟨skipOne (value x) (value ys)%(2^w-1),Nat.mod_lt _ p⟩ : Fin (2^w-1))
  have z : 2^w≤2^w-1 := by
    apply minimum h code
    intro i j f g y
    apply value_injective ((e i f).trans (e j g).symm)
    have t := congrArg Fin.val y
    change skipOne (value x) (v i)%(2^w-1)=skipOne (value x) (v j)%(2^w-1) at t
    rw [Nat.mod_eq_of_lt (b i f),Nat.mod_eq_of_lt (b j g)] at t
    have u := a i f
    have r := a j g
    change v i=v j
    unfold skipOne at t
    split at t <;> split at t <;> omega
  omega

end Rule30.Two.Six.Valve.Learn.Lower
