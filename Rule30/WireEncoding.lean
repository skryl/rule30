import Rule30.Wire

/-! Embed any finite binary message in one fixed periodic background.
The two tails are copies of the same blank block in physical order. -/
namespace Rule30.Wire
open Plan.Planes

def payload : List Bool → List Bool
  | [] => []
  | b::bs => payload bs ++ code (some b)

@[simp] theorem length_payload (w : List Bool) : (payload w).length = 48*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [payload, ih, Nat.mul_succ]

private theorem inside (w : List Bool) (n j : Nat) (hn : n < w.length) (hj : j < 48) :
    (payload w)[48*(w.length-1-n)+j]? = (code w[n]?)[j]? := by
  induction w generalizing n with
  | nil => simp at hn
  | cons b w ih =>
    rw [payload, List.length_cons]
    cases n with
    | zero =>
      rw [List.getElem?_append_right (by rw [length_payload]; omega),
        show 48*(w.length+1-1-0)+j-(payload w).length = j by rw [length_payload]; omega]
      rfl
    | succ n =>
      simp only [List.length_cons] at hn
      rw [List.getElem?_append_left (by rw [length_payload]; omega), List.getElem?_cons_succ,
        show w.length+1-1-(n+1) = w.length-1-n by omega, ih n (by omega)]

def encoding : Encoding where
  start w := 48 - 48*w.length
  data := payload
  left := ⟨(code none).reverse, by simp⟩
  right := ⟨code none, by simp⟩

def message (w : List Bool) (i : Int) : Symbol :=
  if i < 0 then none else w[i.toNat]?

private theorem site (w : List Bool) (i : Int) (j : Nat) (hj : j < 48) :
    (code (message w i))[j]? = some (encoding.row w (-48*i+j)) := by
  simp only [Encoding.row, encoding, length_payload, message]
  by_cases past : i < 0
  · rw [if_pos past, if_neg (by omega), dif_neg (by omega), Period.read, List.get_eq_getElem,
      List.getElem?_eq_getElem (by simp [hj])]
    congr 2
    simp only [size]
    omega
  rw [if_neg past]
  by_cases after : ↑w.length ≤ i
  · rw [if_pos (by omega), List.getElem?_eq_none (show w.length ≤ i.toNat by omega), Period.read, List.get_eq_getElem,
      List.getElem_reverse, List.getElem?_eq_getElem (by simp [hj])]
    congr 2
    simp only [List.length_reverse, size]
    omega
  rw [if_neg (by omega), dif_pos (by omega)]
  have eq := inside w i.toNat j (by omega) hj
  rw [show 48*(w.length-1-i.toNat)+j = (-48*i+↑j-(48-48*↑w.length)).toNat by omega,
    List.getElem?_eq_getElem (by rw [length_payload]; omega)] at eq
  exact eq.symm

/-- Initialization on the integer line, including both infinite tails. -/
theorem carries (w : List Bool) : Carries (encoding.row w) (message w) := by
  intro i
  apply List.ext_getElem
  · simp
  intro j hj hj'
  have h := site w i j (by simpa)
  rw [List.getElem?_eq_getElem hj', Option.some.injEq] at h
  rw [get_slice, h]

/-- The three codewords are disjoint. -/
theorem unique (u v : Symbol) (eq : code u = code v) : u = v := by
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> first | rfl | (exfalso; revert eq; decide)

/-- The detector indicates precisely the next message bit, or the end,
and all three detectors are silent between the clock ticks. -/
theorem observe (w : List Bool) (t : Nat) (v : Symbol) :
    (detector v).fires (run (encoding.row w) t) ↔ t%48 = 0 ∧ w[t/48]? = v := by
  rw [(carries w).detect]
  simp [message, show ¬ (↑(t/48 : Nat) : Int) < 0 by omega]

/-- The complete unread suffix is present in space at each clock tick. -/
theorem tape (w : List Bool) (n k : Nat) :
    slice (run (encoding.row w) (48*n)) (-48*k) 48 = code ((w.drop n)[k]?) := by
  rw [(carries w).clock n k, List.getElem?_drop]
  simp [message, show ¬ (↑k + ↑n : Int) < 0 by omega, show (↑k + ↑n : Int).toNat = n+k by omega]

/-- Once a blank first reaches the reader, every later sample is blank. -/
theorem end_time (w : List Bool) (t : Nat) :
    (detector none).fires (run (encoding.row w) t) ↔ t%48 = 0 ∧ 48*w.length ≤ t := by
  rw [observe, List.getElem?_eq_none_iff]
  omega

/-- Once only the periodic blank tail is in the cone after removing
whole translations, every fixed observation repeats after 48 ticks. -/
def settled (w : List Bool) (d : Detector) :=
  (d.start + d.pattern.length - encoding.start w).toNat + 24

private theorem past (w : List Bool) (t : Nat) (k : Int)
    (left : k+t < encoding.start w) :
    run (encoding.row w) t (k-48) = run (encoding.row w) t k := by
  induction t generalizing k with
  | zero =>
    rw [run, Encoding.row, Encoding.row, if_pos (by omega), if_pos (by omega)]
    rw [show (encoding.start w - (k-48) - 1).toNat = (encoding.start w - k - 1).toNat + 48 by omega]
    simp [Period.read, encoding, Nat.add_mod_right]
  | succ n ih =>
    rw [run, step, step, show k-48-1 = k-1-48 by omega, show k-48+1 = k+1-48 by omega,
      ih (k-1) (by omega), ih k (by omega), ih (k+1) (by omega)]

theorem periodic (w : List Bool) (d : Detector) (t : Nat) (late : settled w d ≤ t) :
    d.fires (run (encoding.row w) (t+48)) ↔ d.fires (run (encoding.row w) t) := by
  have eq (k : Fin d.pattern.length) :
      run (encoding.row w) (t+48) (d.start+k.val) = run (encoding.row w) t (d.start+k.val) := by
    rw [show t+48 = 12*(t/12+4)+t%12 by omega,
        travel (carries w).shift, show d.start+↑k.val-12*↑(t/12+4) =
          d.start+↑k.val-12*↑(t/12 : Nat)-48 by omega, past w _ _ (by unfold settled at late; omega),
        ← travel (carries w).shift (t/12) (t%12), show 12*(t/12)+t%12 = t by omega]
  simp only [Detector.fires, eq]

/-- Any stationary detector on this pure channel has decidable reachability. -/
theorem bounded (w : List Bool) (d : Detector) :
    d.eventually (encoding.row w) ↔
      ∃ t < settled w d + 48, d.fires (run (encoding.row w) t) := by
  constructor
  · rintro ⟨t, hit⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t < settled w d + 48
      · exact ⟨t, early, hit⟩
      apply ih (t-48) (by omega)
      rw [← periodic w d _ (by omega), Nat.sub_add_cancel (by omega)]
      exact hit
  · rintro ⟨t, _, hit⟩
    exact ⟨t, hit⟩

end Rule30.Wire
