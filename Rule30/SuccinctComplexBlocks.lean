import Rule30.SuccinctComplexSeparation

/-! The real compiler prints one block per assignment, preceded
by a gap of at least C records except for the first block.
A high preceded by C zeros therefore exposes the displacement. -/
namespace Rule30.Succinct.Complex.Windows
open Nor
set_option Elab.async false
set_option maxHeartbeats 4000000

def base (P : Nat) (D : Nat → Nat) (k : Nat) := k*P+D k

structure Layout (w : Word) (C P n S : Nat) where
  D : Nat → Nat
  room : ∀k<n,D k+C≤S
  grow : ∀k l,k<l → l<n → D k+C≤D l
  marked : ∀k<n,∀t<P,C ∣ t → w.bit (base P D k+t)=true
  cover : ∀x<w.width,w.bit x=true → ∃k<n, base P D k≤x ∧ x<base P D k+P

theorem zeroLow (n i : Nat) : (Word.zeros n).bit i=false := by
  rw [Word.bit,Word.exact_lookup,Word.zeros_expand,List.getElem?_replicate]
  split <;> rfl

theorem inside (w : Word) (n i : Nat) (h : (fill n w).bit i=true) :
    i<w.width ∧ w.bit i=true := by
  by_cases a : i<w.width
  · rw [fill_bit a] at h;exact ⟨a,h⟩
  rw [fill,show i=w.width+(i-w.width) by omega,late,zeroLow] at h
  contradiction

theorem hot (o i : Nat) (p : Program) : (logic o p i).bit 0=true := by
  induction p generalizing i with
  | nil => rfl
  | cons g p ih =>
    have a : 0<(logic o p (i+1)).width := by rw [Nor.width];exact pos _
    rw [logic,stage,fill_bit (by simp only [Word.width];omega),
      Word.copies_bit _ _ _ (by simp only [Word.width];omega),Nat.zero_mod,
      early _ _ _ (by rw [Word.width];omega),
      Word.copies_bit _ _ _ (by omega),Nat.zero_mod,ih]

theorem spread (m r : Nat) (p : Program) (o i : Nat) :
    Nonempty (Layout (feed m p o r i) (cap p) (stride m p) (2^r) (4^r*cap p)) := by
  induction r generalizing i with
  | zero =>
    refine ⟨fun _ => 0, ?_,?_,?_,?_⟩
    · simp
    · intro k l a b;rw [Nat.pow_zero] at b;omega
    · intro k l t a d
      rw [Nat.pow_zero] at l
      rw [feed,base,show k=0 by omega,Nat.zero_mul,Nat.add_zero,Nat.zero_add,
        fill_bit (by rw [Word.width,Nor.width];exact a),
        Word.copies_bit _ _ _ (by rw [Nor.width];exact a),Nor.width,
        Nat.mod_eq_zero_of_dvd d,hot]
    intro x l h
    rw [feed] at h
    have a := (inside _ _ _ h).1
    rw [Word.width,Nor.width] at a
    exact ⟨0,by decide,by simp [base],by simpa [base,stride] using a⟩
  | succ r ih =>
    obtain ⟨u⟩ := ih (i+1)
    let P := stride m p
    let C := cap p
    let n := 2^r
    let S := 4^r*C
    let V := S+weight p o i
    let W := feed m p o r (i+1)
    let K := pivot m p o r i
    have ec : W.width=n*P+S := Nor.size _ _ _ _ _
    have ek : K=n*P+V := by unfold K pivot span P n V S C;omega
    have y : W.width≤K := by rw [ec,ek];unfold V;omega
    have a : 0<C := pos _
    have b : C≤S := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have d : V+C≤4*S := by have j : weight p o i<C := light _ _ _;unfold V;omega
    let f := fun k => if k<n then u.D k else V+u.D (k-n)
    have e (k : Nat) : base P f (n+k)=K+base P u.D k := by
      unfold base f
      rw [if_neg (by omega),Nat.add_sub_cancel_left,Nat.add_mul,ek];omega
    rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc 4,feed]
    change Nonempty (Layout (fill _ (.copies 2 (fill K W))) C P (n*2) (4*S))
    refine ⟨f,?_,?_,?_,?_⟩
    · intro k l
      unfold f
      split
      next z => have q : u.D k+C≤S := u.room _ z;omega
      next z => have q : u.D (k-n)+C≤S := u.room _ (by change k-n<n;omega)
                have j : weight p o i<C := light _ _ _
                unfold V;omega
    · intro k l h t
      unfold f
      split
      next z =>
        split
        next zz => exact u.grow _ _ h zz
        next zz => have q : u.D k+C≤S := u.room _ z;unfold V;omega
      next z =>
        rw [if_neg (by omega)]
        have q : u.D (k-n)+C≤u.D (l-n) := u.grow _ _ (by omega) (by change l-n<n;omega)
        omega
    · intro k l t ht div
      have bound (j : Nat) (z : j<n) : base P u.D j+t<W.width := by
        have q : u.D j+C≤S := u.room _ z
        have x := Nat.mul_le_mul_right P z
        rw [Nat.succ_mul] at x
        unfold base
        rw [ec];omega
      by_cases z : k<n
      · have r := side W false (n:=span m p (r+1)) (bound k z) y
        rw [if_neg (by decide),Nat.zero_add] at r
        have q : base P f k=base P u.D k := by simp [base,f,z]
        rw [q,r];exact u.marked _ z _ ht div
      let j := k-n
      have h : j<n := by unfold j;omega
      have r := side W true (n:=span m p (r+1)) (bound j h) y
      rw [if_pos rfl] at r
      rw [show k=n+j by unfold j;omega,e,Nat.add_assoc,r]
      exact u.marked _ h _ ht div
    intro x l h
    obtain ⟨q,h⟩ := inside _ _ _ h
    rw [Word.copies_bit _ _ _ q,fill_width y] at h
    rw [Word.width,fill_width y] at q
    obtain ⟨l,h⟩ := inside _ _ _ h
    obtain ⟨j,t,g,r⟩ := u.cover _ l h
    change j<n at t
    change base P u.D j≤_ at g
    change _<base P u.D j+P at r
    by_cases z : x<K
    · have s : base P f j=base P u.D j := by simp [base,f,t]
      rw [Nat.mod_eq_of_lt z] at g r
      exact ⟨j,by omega,by rw [s];exact g,by rw [s];exact r⟩
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at g r
    exact ⟨n+j,by omega,by rw [e];omega,by rw [e];omega⟩

end Rule30.Succinct.Complex.Windows
