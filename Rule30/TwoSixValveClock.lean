import Rule30.TwoSixValveHead

/-!
At an end marker the first requested label bit is zero and the
old bit is one. That forces a full aligned wait before the first
possible match. Start observation again at this later time, using
only the fresh row. The resulting first match is unchanged.
-/
namespace Rule30.Two.Six.Valve
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def rounds (s : Board) (i : Nat) (v : Tape) (n : Nat) :=
  Transit.Front.find s.row 1 s.tap i 0 v n

def paint (s : Board) (i : Nat) (v : Tape) (n : Nat) :=
  s.after (2^i*rounds s i v n)

def continueAt (u : Board) (i elapsed : Nat) (v : Tape) (n : Nat) :=
  paint (u.after (2^i-elapsed)) i v n

variable {s : Board} {i n j : Nat} {v : Tape}

theorem matched (h : Calibrated s) (i : Nat) (v : Tape) (n : Nat) :
    rounds s i v n<2^n ∧ ∀ j<n, (paint s i v n).read (i+j)=v j := by
  obtain ⟨l,g⟩ := h.rays.finds i 0 n v
  exact ⟨l,fun j a => (Log.probe h _).trans (g j a)⟩

theorem first (h : Calibrated s) {k : Nat}
    (e : ∀ j<n, (s.after (2^i*k)).read (i+j)=v j) : rounds s i v n≤k := by
  by_cases b : k<2^n
  · have f : rounds s i v n=k := h.rays.unique (n:=n) (t:=0) (i:=i) b
      (fun j g => (Log.probe h _).symm.trans (e j g))
    exact Nat.le_of_eq f
  exact Nat.le_trans (Nat.le_of_lt (matched h i v n).1) (by omega)

theorem positive (h : Calibrated s) (b : 0<n) (e : s.read i≠v 0) :
    0<rounds s i v n := by
  have a := (matched h i v n).2 0 b
  by_cases f : rounds s i v n=0
  · rw [paint,f,Nat.mul_zero,Log.after_zero,Nat.add_zero] at a
    exact False.elim (e a)
  omega

theorem later (h : Calibrated s) (b : 0<n) (e : s.read i≠v 0) :
    1+rounds (s.after (2^i)) i v n=rounds s i v n := by
  let u := s.after (2^i)
  have g : Calibrated u := h.after _
  have a : rounds s i v n≤1+rounds u i v n := by
    apply first h
    intro j l
    rw [Nat.mul_add,Nat.mul_one,←Log.after_add]
    exact (matched g i v n).2 j l
  have q : rounds u i v n≤rounds s i v n-1 := by
    apply first g
    intro j l
    have p := positive h b e
    rw [show u=s.after (2^i) from rfl,Log.after_add,
      show 2^i+2^i*(rounds s i v n-1)=2^i*rounds s i v n by
        have y := Nat.mul_add (2^i) 1 (rounds s i v n-1)
        rw [Nat.mul_one,show 1+(rounds s i v n-1)=rounds s i v n by omega] at y
        exact y.symm]
    exact (matched h i v n).2 j l
  have := positive h b e
  unfold u at *
  omega

theorem resume (h : Calibrated s) (b : 0<n) (e : s.read i≠v 0) (l : j≤2^i) :
    continueAt (s.after j) i j v n=paint s i v n := by
  rw [continueAt,Log.after_add,Nat.add_sub_of_le l,paint,paint,←later h b e,
    Nat.mul_add,Nat.mul_one,Log.after_add]

theorem first_one {w : List Nat} {o : Nat} (h : Log.Holds s o w) :
    s.read (Log.address o w.length)=true :=
  (show ∀ p q r : Bool, Log.triple p q r=7 → p=true by decide) _ _ _ h.endAt

theorem space {m : Nat} {w : List Nat} {a : Log.Entry m}
    (z : Log.valid a) (h : Head s) (x : Bool) :
    ticks s (Six.data a.2 0) x<2^(Log.address (Ray.ROM.length m) (w++Log.raw a).length) := by
  have u := (reached h (z.2 0) x).1
  have q : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
  have t := Nat.mul_le_mul_right (m+1) q
  have r := z.1
  have v : 10≤Log.address (Ray.ROM.length m) (w++Log.raw a).length := by
    simp only [Log.address,Ray.ROM.length,Log.raw,Log.labels,List.length_append,
      List.length_replicate]
    omega
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) v)
  unfold ticks;omega

end Rule30.Two.Six.Valve
