import Rule30.CompassBellReflect

/-!
A raw record may have any number of separators. Odd rank marks
at its last bit. Even rank recirculates, with half the signed rank.
Zero never marks. This is a claim about the actual tag queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

theorem length (xs : Bits) : (body xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [show body (b::xs)=atom b++body xs from rfl,List.length_append,ih,
        show (atom b).length=3 by cases b <;> rfl,List.length_cons]
    omega

theorem size (xs : Bits) : (tagged xs).length=3*(xs.length+1) := by
  rw [tagged,List.length_append,length,show stop.length=3 from rfl]
  omega

theorem shrinking (xs : Bits) (z : Int) : (retain z xs).length ≤ xs.length := by
  induction xs generalizing z with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    have a : (emit z b).length ≤ 1 := by
      cases b <;> by_cases h : z%2=0 <;> simp [emit,h]
    have g := ih (put z b)
    rw [retain,List.length_append,List.length_cons]
    omega

theorem body_read (xs : Bits) : Reads 0 (body xs) (phase (rank xs)) (body (down xs)) :=
  by simpa only [show phase (-1)=0 by decide +kernel] using passage xs (-1)

theorem restore (xs : Bits) (h : rank xs%2=0) :
    Reads 0 (tagged xs) 0 (tagged (down xs)) := by
  have p := body_read xs
  rw [show phase (rank xs)=3 by simp [phase,h]] at p
  exact p.join finish

theorem hit (xs w : Bits) (h : rank xs%2≠0) :
    FirstMark (start (tagged xs++w)) ((tagged xs).length-1) := by
  have p := body_read xs
  rw [show phase (rank xs)=0 by simp [phase,h]] at p
  have q := p (stop++w)
  rw [List.append_assoc stop] at q
  rw [tagged,List.append_assoc,List.length_append,show stop.length=3 from rfl]
  exact q.transfer (rings _)

theorem circulate (xs : Bits) (e : rank xs=0) : ¬Reaches (beginAt xs) := by
  rintro ⟨k,q⟩
  change Mark (At (beginAt xs) k) at q
  induction k using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    have p := (restore xs (by rw [e];decide)).whole
    by_cases a : k<(tagged xs).length
    · exact p.quiet a q
    have l := size xs
    rw [beginAt,show k=(tagged xs).length+(k-(tagged xs).length) by omega,p.arrive] at q
    exact ih _ (by omega) _ (by rw [division,e];decide) q

theorem sooner (xs : Bits) (d : Nat) (b : (rank xs).natAbs<2^d) (z : rank xs≠0) :
    ∃ k, FirstMark (beginAt xs) k ∧ k<d*(tagged xs).length := by
  induction d generalizing xs with
  | zero => rw [Nat.pow_zero] at b;omega
  | succ d ih =>
    rw [Nat.pow_succ] at b
    rw [Nat.succ_mul]
    by_cases h : rank xs%2=0
    · obtain ⟨k,g,l⟩ := ih (down xs) (by rw [division];omega) (by rw [division];omega)
      refine ⟨_,(restore xs h).whole.transfer g,?_⟩
      have c : (down xs).length≤xs.length := shrinking xs _
      have t := Nat.mul_le_mul_left d (show (tagged (down xs)).length≤(tagged xs).length by
        rw [size,size];omega)
      omega
    have v := size xs
    exact ⟨_,by simpa only [List.append_nil] using hit xs [] h,by omega⟩

theorem criterion (xs : Bits) : Reaches (beginAt xs) ↔ rank xs≠0 := by
  constructor
  · exact fun h e => circulate xs e h
  intro h
  obtain ⟨_,m,_⟩ := sooner xs _ Nat.lt_log2_self h
  exact ⟨_,m.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
