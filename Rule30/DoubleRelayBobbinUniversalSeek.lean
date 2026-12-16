import Rule30.DoubleRelayBobbinUniversalRead

/-! The index register counts fields, with exactly three fields for
every instruction. No branch destination is a bit address. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

theorem skip (p x y i n t : Nat) :
    Leap (.pair .skip,pack p x y i (field n t) 0) (.seek,pack p x y i t 0) := by
  induction n with
  | zero => exact readOne .skip p x y i t
  | succ n ih => exact (readZero .skip p x y i n t).trans ih

theorem seek (p x y i n t : Nat) :
    Leap (.seek,pack p x y (i+1) (field n t) 0) (.seek,pack p x y i t 0) :=
  (accept 1 0 (.pair .op0) (pack p x y i (field n t) 0)
    (q:=.seek) (r:=.pair .skip) rfl (I _ _ _ _ _ _) (Nat.one_mul _).symm).trans
    (skip p x y i n t)

theorem seekLine (p x y i op a b t : Nat) :
    Leap (.seek,pack p x y (3*(i+1)) (line op a b t) 0)
      (.seek,pack p x y (3*i) t 0) := by
  rw [Nat.mul_succ]
  exact (seek p x y (3*i+2) op _).trans
    ((seek p x y (3*i+1) a _).trans (seek p x y (3*i) b t))

variable {m : Nat}

theorem seekPast (p x y i : Nat) (a : Instr (Fin m)) (t : Nat) :
    Leap (.seek,pack p x y (3*(i+1)) (emit a t) 0) (.seek,pack p x y (3*i) t 0) := by
  cases a <;> apply seekLine

theorem seekAt (p x y i : Nat) (w : List (Instr (Fin m))) (a : Instr (Fin m))
    (h : w[i]? = some a) :
    ∃ t, Leap (.seek,pack p x y (3*i) (w.foldr emit 0) 0)
      (.pair .op0,pack p x y 0 (emit a t) 0) := by
  induction w generalizing i with
  | nil => simp at h
  | cons f fs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      exact ⟨fs.foldr emit 0,reject 1 0 (.pair .skip) rfl (by simp [testI])⟩
    | succ i =>
      obtain ⟨t,g⟩ := ih i (by simpa using h)
      exact ⟨t,(seekPast p x y i f _).trans g⟩

theorem fetch (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :
    ∃ t, Leap (.copy,number p s)
      (.pair .op0,pack (data p) s.x s.y 0 (emit (p s.pc) t) 0) := by
  obtain ⟨t,h⟩ := seekAt (data p) s.x s.y s.pc.val (List.ofFn p) (p s.pc) (by
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact s.pc.isLt),
        List.getElem_ofFn])
  exact ⟨t,(reload (data p) s.x s.y (3*s.pc.val)).trans h⟩

theorem discard (p x y n t : Nat) :
    Leap (.pair .discard,pack p x y 0 (field n t) 0) (.pair .target,pack p x y 0 t 0) := by
  induction n with
  | zero => exact readOne .discard p x y 0 t
  | succ n ih => exact (readZero .discard p x y 0 n t).trans ih

theorem put (p x y i s : Nat) :
    Leap (.write,pack p x y i s 0) (.pair .target,pack p x y (i+3) s 0) := by
  apply accept 0 7 .stop (pack p x y i s 0) rfl (Nat.one_mul _).symm
  rw [I,I,I]
  omega

theorem collect (p x y i n t : Nat) :
    Leap (.pair .target,pack p x y i (field n t) 0)
      (.copy,pack p x y (i+3*n) 0 0) := by
  induction n generalizing i with
  | zero => exact (readOne .target p x y i t).trans (clear p x y i t)
  | succ n ih =>
    have h := ((readZero .target p x y i n t).trans (put p x y i _)).trans (ih (i+3))
    rwa [show i+3+3*n=i+3*(n+1) by omega] at h

theorem branch (p x y n t : Nat) :
    Leap (.pair .target,pack p x y 0 (field n t) 0)
      (.copy,pack p x y (3*n) 0 0) := by
  simpa only [Nat.zero_add] using collect p x y 0 n t

end Rule30.DoubleRelay.Bobbin.Universal
