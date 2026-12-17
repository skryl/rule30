import Rule30.LampSpineTable

/-!
The finite check branches only when the known prefix of the ordinary
or changed row is too short to certify one of the eleven output cells. A final
one can suppress a dependence on the next unknown bit in Rule 30.
-/
namespace Rule30.Quick.LampSpine
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {i x y k d : Nat}

theorem low (h : Agree x y 11) : x%2048=y%2048 := by
  change x%2^11=y%2^11
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : j<11
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,h j q]
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false q,Bool.false_and,Bool.false_and]

theorem small (x : Nat) : sites x<512 := Nat.mod_lt _ (by decide)

theorem equal (h : Agree x y 11) : sites x=sites y := by
  rw [sites,sites,low h]

theorem xor (h : Agree x y k) (i : Nat) : Agree (vary x i) (vary y i) k := by
  intro j l
  rw [vary,vary,Nat.testBit_xor,Nat.testBit_xor,h j l]

private theorem trim_le (x n : Nat) : trim x n≤n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [trim];split <;> omega

private theorem monotone (x k n m : Nat) (l : n≤m) :
    kept x k m≤kept x k n := by
  induction m with
  | zero => rw [show n=0 by omega];exact Nat.le_refl _
  | succ m ih =>
    by_cases h : n=m+1
    · rw [h];exact Nat.le_refl _
    exact Nat.le_trans (trim_le _ _) (ih (by omega))

theorem same (p : ∀ t, t≤8 → Agree (sweep x t) (sweep y t) 11)
    (q : Agree (Quick.next (vary x i)) (Quick.next (vary y i)) 11) :
    delta x i=delta y i := by
  have r : Agree (Quick.next x) (Quick.next y) 11 := p 8 (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [delta,Nat.testBit_and,equal r]
  by_cases e : j<9
  · have l : j<11 := by omega
    simp only [fresh,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,r j l,q j l,
      p 1 (by decide) j l,p 2 (by decide) j l,p 3 (by decide) j l,p 4 (by decide) j l,
      p 5 (by decide) j l,p 6 (by decide) j l,p 7 (by decide) j l]
  have b : (sites (Quick.next y)).testBit j=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt e)))
  rw [b,Bool.and_false,Bool.and_false]

theorem splitPrefix (x k : Nat) :
    x%2^(k+1)=x%2^k ∨ x%2^(k+1)=x%2^k+2^k := by
  let v := x%2^(k+1)
  have m : v%2^k=x%2^k :=
    Nat.mod_mod_of_dvd _ (by rw [Nat.pow_succ];exact Nat.dvd_mul_right _ _)
  have u : v < 2^k*2 := by rw [←Nat.pow_succ];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  change v=x%2^k ∨ v=x%2^k+2^k
  by_cases z : v<2^k
  · left
    rw [←m,Nat.mod_eq_of_lt z]
  right
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt z),Nat.mod_eq_of_lt (by omega)] at m
  omega

theorem sound (x i : Nat) (b : 19≤k+d)
    (p : test (x%2^k) i k d=true) : connects x i=true := by
  have a := Agree.truncate x k
  induction d generalizing k with
  | zero =>
    have z := same (fun t l => Agree.sweep (a.smaller (by omega)))
      (xor (a.smaller (by omega)) i).sweep
    rw [connects,z]
    exact p
  | succ d ih =>
    rw [test] at p
    split at p
    · next l =>
      have z := same (fun t h => (a.kept t).smaller
        (Nat.le_trans l.1 (monotone _ _ _ _ h))) (((xor a i).kept 8).smaller l.2)
      rw [connects,z]
      exact p
    have q := (Bool.and_eq_true _ _).mp p
    apply ih (k:=k+1) (by omega) _ (Agree.truncate x _)
    rcases splitPrefix x k with l|l
    · rw [l];exact q.1
    rw [l];exact q.2

theorem valid.correct (h : valid x i) : LampSpine.correct x i := by
  have a : Agree x (x%2048) 11 := Agree.truncate x 11
  have b := h.2
  rw [enabled,equal a] at b
  obtain ⟨r,p⟩ := shape ⟨x%2048,by omega⟩ ⟨i,h.1⟩ b
  refine ⟨a.ready (by decide) r,?_⟩
  rw [a.mark (by decide),(xor a i).mark (by decide),enable,a 0 (by decide)]
  exact p

theorem initial (h : Ready x) (m : mark x=true) : valid (Quick.next x) 0 := by
  have u : x%32=19 := by
    have b : Agree x (x%32) 5 := Agree.truncate x 5
    have a : Agree (x%32) x 5 := fun j l => (b j l).symm
    rw [b.mark (by decide)] at m
    exact (show ∀ w : Fin 32, Ready w.val → mark w.val=true → w.val=19 by decide)
      ⟨x%32,by omega⟩ (a.ready (by decide) h) m
  let y := x%2^19
  have l : y<524288 := Nat.mod_lt _ (by decide)
  have z : y%32=19 := by unfold y;rw [show 2^19=524288 by decide];omega
  have s : Agree (Quick.next x) (Quick.next y) 11 := (Agree.truncate x 19).sweep
  have p := starting (y/32) (by omega)
  rw [show 19+32*(y/32)=y by omega] at p
  exact ⟨by decide,by rw [enabled,equal s];exact p⟩

/-- A choice from the current row, requiring no future observations. -/
def pick (x i : Nat) := (delta x i).log2

theorem seen (p : (fresh x).testBit i=true) :
    ∃ t, 0<t ∧ t<8 ∧ (sweep x t).testBit i≠(Quick.next x).testBit i := by
  apply Classical.byContradiction
  intro a
  have e (t : Nat) (l : 0<t ∧ t<8) : (sweep x t).testBit i=(Quick.next x).testBit i :=
    Classical.byContradiction fun h => a ⟨t,l.1,l.2,h⟩
  simp only [fresh,Nat.testBit_or,Nat.testBit_xor,
    e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),
    e 5 (by decide),e 6 (by decide),e 7 (by decide),Bool.xor_self] at p
  contradiction

theorem selected (p : connects x i=true) :
    valid (Quick.next x) (pick x i) ∧ (fresh x).testBit (pick x i)=true ∧
    (Quick.next x).testBit (pick x i) ≠ (Quick.next (vary x i)).testBit (pick x i) := by
  have a : delta x i < 512 := Nat.lt_of_le_of_lt Nat.and_le_right (small _)
  have b : delta x i≠0 := by simpa [connects] using p
  have l : pick x i<9 := (Nat.log2_lt b).mpr a
  have e : (delta x i).testBit (pick x i)=true := by
    rw [Nat.testBit_to_div_mod]
    have q : delta x i/2^pick x i=1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.one_mul];exact Nat.log2_self_le b
      have z := Nat.lt_log2_self (n:=delta x i)
      rw [Nat.pow_succ,Nat.mul_comm] at z
      exact z
    rw [q];rfl
  simp only [delta,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at e
  refine ⟨⟨l,e.2⟩,e.1.2,?_⟩
  intro z
  have v := e.1.1
  rw [z,Bool.xor_self] at v
  contradiction

end Rule30.Quick.LampSpine
