import Rule30.ForwardWallCore

/-!
Physical placement of the nine-bit word and the additional copy of
its first bit. The only required driving condition is on this pair.
-/
namespace Rule30.ForwardWall
open RingScan

def strip (x : Tape) (j : Nat) : Word :=
  ⟨⟨x (j+1),x (j+2),x (j+3),x (j+4),x (j+5)⟩,
    x (j+6),x (j+7),x (j+8),x (j+9)⟩

/-- Agreement up to and including a ray. -/
def Through (x y : Tape) (j : Nat) := ∀ k≤j, x k=y k

def Drive (x : Tape) (j len : Nat) :=
  ∀ t<len, steps x t j=steps x t (j+1) ∧ steps x (t+1) (j+1)=(!steps x t (j+1))

variable {x y : Tape} {j k len m s : Nat}

theorem Through.short (e : Through x y j) (h : k≤j) : Through x y k :=
  fun i b => e i (Nat.le_trans b h)

theorem Through.time (e : Through x y j) (n : Nat) :
    Through (steps x n) (steps y n) j := by
  induction n with
  | zero => exact e
  | succ n ih =>
    intro i h
    rw [steps,steps]
    match i with
    | 0 => exact ih _ h
    | 1 => rw [push,push,ih 1 h,ih 0 (by omega)]
    | i+2 => rw [push,push,ih (i+2) h,ih (i+1) (by omega),ih i (by omega)]

theorem Through.head (e : Through x y (j+5)) : (strip x j).h=(strip y j).h := by
  unfold strip
  rw [e (j+1) (by omega),e (j+2) (by omega),e (j+3) (by omega),e (j+4) (by omega),
    e (j+5) (by omega)]

theorem Through.word (e : Through x y (j+9)) : strip x j=strip y j := by
  unfold strip
  rw [e (j+1) (by omega),e (j+2) (by omega),e (j+3) (by omega),e (j+4) (by omega),
    e (j+5) (by omega),e (j+6) (by omega),e (j+7) (by omega),e (j+8) (by omega),
    e (j+9) (by omega)]

theorem Through.drive (e : Through x y (j+1)) (h : Drive y j len) : Drive x j len := by
  intro t lt
  rw [e.time t j (by omega),e.time t (j+1) (by omega),e.time (t+1) (j+1) (by omega)]
  exact h t lt

theorem Drive.start (h : Drive x j len) (l : s+m≤len) : Drive (steps x s) j m := by
  intro t lt
  rw [←steps_add,←steps_add,←Nat.add_assoc]
  exact h (s+t) (by omega)

theorem Drive.local_step (h : Drive x j len) {t : Nat} (l : t<len) :
    strip (steps x (t+1)) j=(strip (steps x t) j).tick := by
  obtain ⟨eq,flip⟩ := h t l
  unfold strip
  rw [flip,steps]
  simp only [push,Word.tick,Head.tick,eq,Bool.or_self]

theorem Drive.law (h : Drive x j len) {t : Nat} (l : t≤len) :
    strip (steps x t) j=(strip x j).after t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [h.local_step (by omega),ih (by omega),Word.after]

/-- A record bank is sampled over eight consecutive physical rows. -/
structure Slot where
  base : Nat
  delay : Nat
  deriving DecidableEq, Repr

def Slot.anchor (b : Slot) (x : Tape) := (strip (steps x b.delay) b.base).state

structure Block (x : Tape) (b : Slot) : Prop where
  lane : b.delay<8
  drive : Drive x b.base 80
  ready : (strip (steps x b.delay) b.base).h.ready

def locate (x : Tape) (j : Nat) : Slot := ⟨j,(strip x j).h.delay⟩

theorem located (h : Drive x j 80) : Block x (locate x j) := by
  have a := (strip x j).h.align
  refine ⟨a.1,h,?_⟩
  dsimp only [locate]
  rw [h.law (by have := a.1; omega),Word.head]
  exact a.2

def phase (n : Nat) := 8*(n%8)

theorem short (n : Nat) : phase n≤56 := by unfold phase; omega

variable {b : Slot}

theorem Block.copy (h : Block x b) (a : Through y x (b.base+9)) : Block y b := by
  refine ⟨h.lane, (a.short (by omega)).drive h.drive, ?_⟩
  rw [(a.time _).word]
  exact h.ready

theorem Block.same (a : Through y x (b.base+9)) : b.anchor y=b.anchor x := by
  rw [Slot.anchor,Slot.anchor,(a.time _).word]

theorem Block.sample (h : Block x b) (n : Nat) :
    strip (steps x (phase n+b.delay)) b.base=((b.anchor x).advance n).word := by
  have dh := h.lane
  have t := short n
  rw [Nat.add_comm,steps_add,(h.drive.start (show b.delay+64≤80 by omega)).law
    (show phase n≤64 by omega),← Word.encode _ h.ready]
  change (b.anchor x).word.after (8*(n%8))=_
  rw [State.schedule,State.reduced]

theorem Block.running (h : Block x b) (n : Nat) :
    Drive (steps x (phase n+b.delay)) b.base 8 := by
  have := short n
  have := h.lane
  exact h.drive.start (by omega)

theorem Block.settled (h : Block x b) :
    Drive (steps x b.delay) b.base 64 := by
  have := h.lane
  exact h.drive.start (by omega)

theorem Block.move (h : Block x b) (n t : Nat) (ht : t≤8) :
    strip (steps x (phase n+b.delay+t)) b.base=((b.anchor x).advance n).word.after t := by
  rw [steps_add,(h.running n).law ht,h.sample]

end Rule30.ForwardWall
