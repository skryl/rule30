import Rule30.DoubleRelayBobbinUniversalSeek

/-! All five source instructions, including both conditional exits,
return to the common entry or reach a genuine halt. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

def opcode : Nat → Stage
  | 1 => .upX
  | 2 => .upY
  | 3 => .downX
  | 4 => .downY
  | _ => .stop

theorem decode (p x y t n : Nat) (h : n<5) :
    Leap (.pair .op0,pack p x y 0 (field n t) 0) (opcode n,pack p x y 0 t 0) := by
  cases n with
  | zero => exact readOne .op0 p x y 0 t
  | succ n =>
    apply (readZero .op0 p x y 0 n t).trans
    cases n with
    | zero => exact readOne .op1 p x y 0 t
    | succ n =>
      apply (readZero .op1 p x y 0 n t).trans
      cases n with
      | zero => exact readOne .op2 p x y 0 t
      | succ n =>
        apply (readZero .op2 p x y 0 n t).trans
        cases n with
        | zero => exact readOne .op3 p x y 0 t
        | succ n =>
          have a : n=0 := by omega
          subst n
          exact (readZero .op3 p x y 0 0 t).trans (readOne .op4 p x y 0 t)

theorem upX (p x y a t : Nat) :
    Leap (.upX,pack p x y 0 (field a t) 0)
      (.copy,pack p (x+1) y (3*a) 0 0) := by
  have g : Leap (.upX,pack p x y 0 (field a t) 0)
      (.pair .target,pack p (x+1) y 0 (field a t) 0) :=
    accept 0 10 .stop _ rfl (Nat.one_mul _).symm (X _ _ _ _ _ _)
  exact g.trans (branch _ _ _ _ _)

theorem upY (p x y a t : Nat) :
    Leap (.upY,pack p x y 0 (field a t) 0)
      (.copy,pack p x (y+1) (3*a) 0 0) := by
  have g : Leap (.upY,pack p x y 0 (field a t) 0)
      (.pair .target,pack p x (y+1) 0 (field a t) 0) :=
    accept 0 12 .stop _ rfl (Nat.one_mul _).symm (Y _ _ _ _ _ _)
  exact g.trans (branch _ _ _ _ _)

theorem downX (p x y a t : Nat) :
    Leap (.downX,pack p (x+1) y 0 (field a t) 0)
      (.copy,pack p x y (3*a) 0 0) := by
  have g : Leap (.downX,pack p (x+1) y 0 (field a t) 0)
      (.pair .target,pack p x y 0 (field a t) 0) :=
    accept 10 0 (.pair .discard) _ rfl (X _ _ _ _ _ _) (Nat.one_mul _).symm
  exact g.trans (branch _ _ _ _ _)

theorem downY (p x y a t : Nat) :
    Leap (.downY,pack p x (y+1) 0 (field a t) 0)
      (.copy,pack p x y (3*a) 0 0) := by
  have g : Leap (.downY,pack p x (y+1) 0 (field a t) 0)
      (.pair .target,pack p x y 0 (field a t) 0) :=
    accept 12 0 (.pair .discard) _ rfl (Y _ _ _ _ _ _) (Nat.one_mul _).symm
  exact g.trans (branch _ _ _ _ _)

theorem zeroX (p y a b t : Nat) :
    Leap (.downX,pack p 0 y 0 (field a (field b t)) 0)
      (.copy,pack p 0 y (3*b) 0 0) := by
  have g : Leap (.downX,pack p 0 y 0 (field a (field b t)) 0)
      (.pair .discard,pack p 0 y 0 (field a (field b t)) 0) :=
    reject 10 0 (.pair .target) rfl (by simp [testX])
  exact (g.trans (discard _ _ _ _ _)).trans (branch _ _ _ _ _)

theorem zeroY (p x a b t : Nat) :
    Leap (.downY,pack p x 0 0 (field a (field b t)) 0)
      (.copy,pack p x 0 (3*b) 0 0) := by
  have g : Leap (.downY,pack p x 0 0 (field a (field b t)) 0)
      (.pair .discard,pack p x 0 0 (field a (field b t)) 0) :=
    reject 12 0 (.pair .target) rfl (by simp [testY])
  exact (g.trans (discard _ _ _ _ _)).trans (branch _ _ _ _ _)

variable {m : Nat} (p : Fin m → Instr (Fin m)) (s : Config (Fin m))

theorem stopping (h : stopped p s) : ∃ n, Leap (.copy,number p s) (.stop,n) := by
  obtain ⟨t,u⟩ := fetch p s
  unfold stopped at h
  rw [h] at u
  exact ⟨_,u.trans (decode _ _ _ (field 0 (field 0 t)) 0 (by decide))⟩

theorem instruction (h : ¬ stopped p s) :
    Leap (.copy,number p s) (.copy,number p (Two.step p s)) := by
  obtain ⟨t,u⟩ := fetch p s
  apply u.trans
  unfold stopped at h
  unfold Two.step
  cases e : p s.pc with
  | halt => contradiction
  | incX q =>
    exact (decode (data p) s.x s.y (field q.val (field 0 t)) 1 (by decide)).trans
      (upX _ _ _ _ _)
  | incY q =>
    exact (decode (data p) s.x s.y (field q.val (field 0 t)) 2 (by decide)).trans
      (upY _ _ _ _ _)
  | decX q z =>
    apply (decode (data p) s.x s.y (field q.val (field z.val t)) 3 (by decide)).trans
    cases a : s.x with
    | zero => exact zeroX _ _ _ _ _
    | succ x => exact downX _ _ _ _ _
  | decY q z =>
    apply (decode (data p) s.x s.y (field q.val (field z.val t)) 4 (by decide)).trans
    cases a : s.y with
    | zero => exact zeroY _ _ _ _ _
    | succ y => exact downY _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Universal
