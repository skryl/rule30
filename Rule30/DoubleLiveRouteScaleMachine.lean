import Rule30.DoubleLiveRouteScaleClock

/-!
An ordinary two-register machine with a finite controller Q.
After every consumed pair, advance the controller once. A zero on
the source register with an even positive transfer swaps the two
register roles. The controller then chooses the next reload rate.
An odd final pass accepts on the X side and rejects on the Y side.
-/
namespace Rule30.Two.Scale
open Halve (side used swap_side)

structure Table (Q : Type) where
  advance : Q → Q
  choose : Q → Bool

inductive PC (p : Nat) (Q : Type) where
  | test (s fast fresh half : Bool) (q : Q)
  | inc (s fast : Bool) (q : Q) (i : Fin (rate p fast))
  | reject
  | stop

variable {p m n k u x y e : Nat} {Q : Type} {z : Row}

def hit (p : Nat) (s fast fresh half : Bool) (q : Q) : PC p Q :=
  if half then .inc s fast q ⟨0,rate_pos _ _⟩ else .test s fast fresh true q

def miss (p : Nat) (tab : Table Q) (s fresh half : Bool) (q : Q) : PC p Q :=
  if half then (if s then .reject else .stop)
  else if fresh then .reject else .test (!s) (tab.choose q) true false q

def pay (p : Nat) (tab : Table Q) (s fast : Bool) (q : Q)
    (i : Fin (rate p fast)) : PC p Q :=
  if h : i.val+1<rate p fast then .inc s fast q ⟨i.val+1,h⟩
  else .test s fast false false (tab.advance q)

def program (p : Nat) (tab : Table Q) : PC p Q → Instr (PC p Q)
  | .test s fast fresh half q =>
    let a := hit p s fast fresh half q
    let b := miss p tab s fresh half q
    if s then .decY a b else .decX a b
  | .inc s fast q i =>
    if s then .incX (pay p tab s fast q i) else .incY (pay p tab s fast q i)
  | .reject => .incX .reject
  | .stop => .halt

def orient (s : Bool) (pc : PC p Q) (x y : Nat) : Config (PC p Q) :=
  ⟨pc,if s then y else x,if s then x else y⟩

def test (p k : Nat) (fast : Bool) (q : Q) (x y : Nat) (r : Bool) :=
  orient (side k) (.test (side k) fast (decide (y=0)) r q : PC p Q) x (rate p fast*y)

def credit (p k : Nat) (fast : Bool) (q : Q) (x y : Nat) (i : Fin (rate p fast)) :=
  orient (side k) (.inc (side k) fast q i : PC p Q) x (rate p fast*y+i.val)

variable (tab : Table Q)

theorem taken (s fast fresh half : Bool) (q : Q) (x y : Nat) :
    step (program p tab) (orient s (.test s fast fresh half q) (x+1) y)=
      orient s (hit p s fast fresh half q) x y := by
  cases s <;> simp [step,program,orient]

theorem empty (s fast fresh half : Bool) (q : Q) (y : Nat) :
    step (program p tab) (orient s (.test s fast fresh half q) 0 y)=
      orient s (miss p tab s fresh half q) 0 y := by
  cases s <;> rfl

theorem received (s fast : Bool) (q : Q) (i : Fin (rate p fast)) (x y : Nat) :
    step (program p tab) (orient s (.inc s fast q i) x y)=
      orient s (pay p tab s fast q i) x (y+1) := by
  cases s <;> rfl

theorem changeSide (s fast : Bool) (q : Q) (y : Nat) :
    orient s (.test (!s) fast true false q : PC p Q) 0 y=
      orient (!s) (.test (!s) fast true false q) y 0 := by
  cases s <;> rfl

/-- Increment index i denotes the number of credits already paid
for the pair. The new controller state is installed only after the
last INC instruction. -/
inductive Rel (p : Nat) (Q : Type) : Config (PC p Q) → Row → Prop where
  | test {m n k u x y fast r z} {q : Q} (a : At p m n k u x (used y r) z) :
      Rel p Q (Scale.test p k fast q x y r) (run z (scan p m k u (used y r)))
  | inc {m n k u x y fast z} {q : Q} {i : Fin (rate p fast)}
      (a : At p m n k u (x+1) (2*y+1) z) :
      Rel p Q (credit p k fast q x y i) (run z (scan p m k u (2*y+1)+1+i.val))
  | reject {x y z} (a : ¬Halve.alarm.eventually z) : Rel p Q ⟨.reject,x,y⟩ z
  | stop {x y z} (a : Halve.alarm.fires z) : Rel p Q ⟨.stop,x,y⟩ z

def Next (s : Config (PC p Q)) (z : Row) :=
  ∃ t : Nat, 0<t ∧ Rel p Q (step (program p tab) s) (run z t) ∧
    ∀ j<t, ¬Halve.alarm.fires (run z j)

variable {s : Config (PC p Q)} {fast r : Bool} {q : Q}

/-- Both source orientations use the same physical nonzero probe. -/
theorem live (h : Rel p Q s z) :
    match program p tab s.pc with
    | .decX _ _ => Halve.positive z=decide (0<s.x)
    | .decY _ _ => Halve.positive z=decide (0<s.y)
    | _ => True := by
  cases h with
  | @test m n k u x y fast r z q a =>
    cases e : side k <;> simp only [test,orient,e,program,if_true,Bool.false_eq_true,if_false]
      <;> exact a.test
  | @inc m n k u x y fast z q i a =>
    cases e : side k <;> simp [credit,orient,e,program]
  | _ => trivial

theorem debit (a : At p m n k u (x+1) (used y r) z) :
    Next tab (test p k fast q (x+1) y r) (run z (scan p m k u (used y r))) := by
  rw [Next,test,taken]
  have l := a.space fast
  have g := rate_pos p fast
  cases r with
  | false =>
    refine ⟨stride p m k u,by omega,?_,a.moving⟩
    rw [← run_add,← distance]
    exact .test (r:=true) a.debit
  | true =>
    refine ⟨1,by decide,?_,fun t b => a.moving t (by omega)⟩
    rw [← run_add]
    exact .inc (i:=⟨0,rate_pos _ _⟩) a

theorem earn (a : At p m n k u (x+1) (2*y+1) z) (i : Fin (rate p fast)) :
    Next tab (credit p k fast q x y i) (run z (scan p m k u (2*y+1)+1+i.val)) := by
  rw [Next,credit,received,pay]
  have g := a.space fast
  have l := i.isLt
  split
  · rename_i h
    refine ⟨1,by decide,?_,?_⟩
    · rw [← run_add,Nat.add_assoc (scan _ _ _ _ _ + 1) i.val 1,
        Nat.add_assoc (rate p fast*y) i.val 1]
      exact .inc (i:=⟨i.val+1,h⟩) a
    intro j b
    rw [Nat.add_assoc (scan _ _ _ _ _) 1 i.val,run_add z (scan _ _ _ _ _),
      ← run_add (run z (scan _ _ _ _ _))]
    exact a.moving (1+i.val+j) (by omega)
  have e : i.val+1=rate p fast := by omega
  refine ⟨stride p m k u-(1+i.val),by omega,?_,?_⟩
  · rw [← run_add,Nat.add_assoc (scan _ _ _ _ _) 1 i.val,Nat.add_assoc (scan _ _ _ _ _) (1+i.val) _,
      Nat.add_sub_of_le (by omega),← distance,
      Nat.add_assoc (rate p fast*y) i.val 1,e,← Nat.mul_succ]
    have b := a.debit
    rw [show 2*y+1+1=used (y+1) false by simp [used,Nat.mul_add,Nat.add_assoc]] at b ⊢
    exact .test b
  intro j b
  rw [Nat.add_assoc (scan _ _ _ _ _) 1 i.val,run_add z (scan _ _ _ _ _),
    ← run_add (run z (scan _ _ _ _ _))]
  exact a.moving (1+i.val+j) (by omega)

end Rule30.Two.Scale
