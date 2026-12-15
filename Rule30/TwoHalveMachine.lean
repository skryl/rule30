import Rule30.TwoHalveClock

/-!
Repeated division by two, as ordinary Minsky instructions. Side false
drains X into Y, side true drains Y into X. The bits record whether
the receiver is still empty and whether a first unit of the next pair
has already been consumed. A pair earns exactly one increment.
-/
namespace Rule30.Two.Halve

inductive PC where
  | test (side fresh half : Bool)
  | earn (side : Bool)
  | reject
  | stop
  deriving DecidableEq, Repr

def hit (side fresh half : Bool) :=
  if half then PC.earn side else .test side fresh true

def miss (side fresh half : Bool) : PC :=
  if half then (if fresh then .stop else .reject)
  else (if fresh then .reject else .test (!side) true false)

def program : PC → Instr PC
  | .test s f r =>
    if s then .decY (hit s f r) (miss s f r) else .decX (hit s f r) (miss s f r)
  | .earn s => if s then .incX (.test s false false) else .incY (.test s false false)
  | .reject => .incX .reject
  | .stop => .halt

def side (k : Nat) := decide (k%2=1)

theorem swap_side (k : Nat) : side (k+1)=(!side k) := by
  by_cases a : k%2=1
  · rw [side,side,decide_eq_true a,decide_eq_false (by omega)];rfl
  rw [side,side,decide_eq_false a,decide_eq_true (by omega)];rfl

def orient (s : Bool) (q : PC) (x y : Nat) : Config PC :=
  ⟨q,if s then y else x,if s then x else y⟩

private theorem test_hit (s f r : Bool) (x y : Nat) :
    step program (orient s (.test s f r) (x+1) y)=orient s (hit s f r) x y := by
  cases s <;> simp [step,program,orient]

private theorem test_miss (s f r : Bool) (y : Nat) :
    step program (orient s (.test s f r) 0 y)=orient s (miss s f r) 0 y := by
  cases s <;> rfl

private theorem received (s : Bool) (x y : Nat) :
    step program (orient s (.earn s) x y)=orient s (.test s false false) x (y+1) := by
  cases s <;> rfl

private theorem changeSide (s : Bool) (y : Nat) :
    orient s (.test (!s) true false) 0 y=orient (!s) (.test (!s) true false) y 0 := by
  cases s <;> rfl

def test (k x y : Nat) (r : Bool) :=
  orient (side k) (.test (side k) (decide (y=0)) r) x y

def add (k x y : Nat) := orient (side k) (.earn (side k)) x y

/-- The number consumed from the active register, including any
unpaired unit. -/
def used (y : Nat) (r : Bool) := 2*y+r.toNat

inductive Rel : Config PC → Row → Prop
  | test {m n k x y r z} (a : At m n k x (used y r) z) :
      Rel (test k x y r) (run z (scan m k (used y r)))
  | add {m n k x y z} (a : At m n k (x+1) (2*y+1) z) :
      Rel (add k x y) (run z (scan m k (2*y+1)+1))
  | reject {i j z} (a : ¬alarm.eventually z) : Rel ⟨.reject,i,j⟩ z
  | stop {z} (a : alarm.fires z) : Rel ⟨.stop,0,0⟩ z

def Next (u : Config PC) (z : Row) :=
  ∃ t : Nat, 0<t ∧ Rel (step program u) (run z t) ∧
    ∀ j<t, ¬alarm.fires (run z j)

variable {m n k x y : Nat} {r : Bool} {z : Row} {s : Config PC}

theorem live (h : Rel s z) :
    match program s.pc with
    | .decX _ _ => positive z=decide (0<s.x)
    | .decY _ _ => positive z=decide (0<s.y)
    | _ => True := by
  cases h with
  | @test m n k x y r z a =>
    have aux (s : Bool) :
        let c := orient s (.test s (decide (y=0)) r) x y
        match program c.pc with
        | .decX _ _ => positive (run z (scan m k (used y r)))=decide (0<c.x)
        | .decY _ _ => positive (run z (scan m k (used y r)))=decide (0<c.y)
        | _ => True := by cases s <;> exact a.test
    exact aux (side k)
  | @add m n k x y z a =>
    have aux (s : Bool) :
        let c := orient s (.earn s) x y
        match program c.pc with
        | .decX _ _ => positive (run z (scan m k (2*y+1)+1))=decide (0<c.x)
        | .decY _ _ => positive (run z (scan m k (2*y+1)+1))=decide (0<c.y)
        | _ => True := by cases s <;> trivial
    exact aux (side k)
  | _ => trivial

private theorem debit (a : At m n k (x+1) (used y r) z) :
    Next (test k (x+1) y r) (run z (scan m k (used y r))) := by
  rw [Next,test,test_hit]
  cases r with
  | false =>
    refine ⟨stride k,by have := long k;omega,?_,a.moving⟩
    rw [← run_add,← distance]
    exact .test (r:=true) a.debit
  | true =>
    refine ⟨1,by decide,?_,fun t l => a.moving t (by have := long k;omega)⟩
    rw [← run_add]
    exact .add a

private theorem earn (a : At m n k (x+1) (2*y+1) z) :
    Next (add k x y) (run z (scan m k (2*y+1)+1)) := by
  have l := long k
  rw [Next,add,received]
  refine ⟨stride k-1,by omega,?_,?_⟩
  · rw [← run_add,Nat.add_assoc,show 1+(stride k-1)=stride k by omega,← distance,
      show 2*y+1+1=used (y+1) false by simp [used,Nat.mul_add,Nat.add_assoc]]
    have h := a.debit
    rw [show 2*y+1+1=used (y+1) false by simp [used,Nat.mul_add,Nat.add_assoc]] at h
    change Rel (test k x (y+1) false) _
    exact .test h
  intro t v
  rw [run_add,← run_add (run z (scan m k (2*y+1)))]
  exact a.moving (1+t) (by omega)

private theorem reject (z : Row) (a : ¬alarm.eventually z) (u v t : Nat) :
    ∃ d : Nat, 0<d ∧ Rel ⟨.reject,u,v⟩ (run (run z t) d) ∧
      ∀ j<d, ¬alarm.fires (run (run z t) j) := by
  refine ⟨1,by decide,.reject ?_,?_⟩
  · rintro ⟨j,g⟩
    rw [← run_add,← run_add] at g
    exact a ⟨_,g⟩
  intro j _ g
  rw [← run_add] at g
  exact a ⟨_,g⟩

private theorem zero (a : At m n k 0 (used y r) z) :
    Next (test k 0 y r) (run z (scan m k (used y r))) := by
  rw [Next,test,test_miss]
  cases y with
  | zero =>
    cases r with
    | false => exact reject z a.empty _ _ _
    | true =>
      refine ⟨59,by decide,?_,a.accept.2⟩
      rw [← run_add]
      change Rel (orient (side k) .stop 0 0) _
      simp only [orient,ite_self]
      exact .stop a.accept.1
  | succ y =>
    cases r with
    | true =>
      simp only [Nat.succ_ne_zero,decide_false,miss,if_true,Bool.false_eq_true,if_false,orient]
      exact reject z a.odd _ _ _
    | false =>
      simp only [Nat.succ_ne_zero,decide_false,miss,if_true,Bool.false_eq_true,if_false,
        changeSide]
      rw [← swap_side]
      let t := scan m k (2*(y+1))
      let u := scan m (k+1) 0
      have l : t<u := a.turn.1
      refine ⟨u-t,by omega,?_,?_⟩
      · change Rel (test (k+1) (y+1) 0 false) (run (run z t) (u-t))
        rw [← run_add,show t+(u-t)=u by omega]
        exact .test a.next
      intro j v
      change ¬alarm.fires (run (run z t) j)
      rw [← run_add]
      exact a.turn.2 (t+j) (Nat.le_add_right _ _) (by change t+j<u;omega)

theorem instruction (h : Rel s z) (l : ¬stopped program s) : Next s z := by
  cases h with
  | @test m n k x y r z a =>
    cases x with
    | zero => exact zero a
    | succ x => exact debit a
  | add a => exact earn a
  | reject a => exact reject _ a _ _ 0
  | stop a => exact False.elim (l rfl)

theorem finished (h : Rel s z) (l : stopped program s) : alarm.fires z := by
  cases h with
  | stop a => exact a
  | @test m n k x y r z a =>
    simp only [stopped,test,orient,program] at l
    split at l <;> contradiction
  | @add m n k x y z a =>
    simp only [stopped,add,orient,program] at l
    split at l <;> contradiction
  | reject a => contradiction

def simulation : Realizes program alarm where
  Rel := Rel
  advance := instruction
  finish h l := ⟨0,finished h l⟩

end Rule30.Two.Halve
