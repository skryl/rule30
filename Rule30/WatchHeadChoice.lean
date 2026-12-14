import Rule30.Quad.Suffix
import Rule30.Ruler

/-!
Two alternating selectors. One round changes exactly one of two
independent data bits, restoring the other. On the next round a
physical read uses the changed bit. In the 32-tick layout this
read is the new accumulator, available on every subsequent round.
-/
namespace Rule30.HeadChoice
open Ruler (frame add origin)
open Quad.Compact (Suffix)
open Packet (evolve)

inductive Layout where
  | short
  | store
  deriving DecidableEq

def ticks : Layout → Nat
  | .short => 16
  | .store => 32

def control : Layout → Int
  | .short => -5
  | .store => -6

structure State where
  a : Bool
  y : Bool
  z : Bool
  w : Bool
  deriving DecidableEq

def chosen (a : Bool) : Int := if a then -7 else -8

def State.selected (s : State) := if s.a then s.y else s.z
def State.other (s : State) := if s.a then s.z else s.y

def lag : Layout → State → Nat
  | .short, s => if s.a then 6 else 8
  | .store, _ => 32

def advance (m : Layout) (s : State) : State :=
  let q := match m with
    | .short => s.a || (s.y == s.z)
    | .store => s.other
  ⟨!s.a,s.y ^^ s.a,s.z ^^ (!s.a),s.w ^^ q⟩

def runState (m : Layout) (s : State) : Nat → State
  | 0 => s
  | n+1 => advance m (runState m s n)

def packed (m : Layout) (s : State) : Nat :=
  let p := match m with
    | .short => 7*2^9 + 16*s.a.toNat
    | .store => 0xe81c*8 + 8*s.a.toNat
  p + 4*s.y.toNat + 2*s.z.toNat + s.w.toNat

/-- The entire suffix from ray −9 is specified. Lower data are free. -/
def Ready (m : Layout) (s : State) (x : Row) := Suffix x (-9) (packed m s)

/-- A finite patch for any independent inputs on two blank tails. -/
def row (m : Layout) (s : State) : Row := fun j =>
  if j< -9 then false else (packed m s).testBit (j+9).toNat

variable {m : Layout} {s : State} {x : Row}

theorem loaded (m : Layout) (s : State) : Ready m s (row m s) := by
  intro i
  rw [row,if_neg (by omega),show (-9+↑i+9:Int).toNat=i by omega]

private theorem size (m : Layout) (s : State) : packed m s<2^19 := by
  obtain ⟨a,y,z,w⟩ := s
  cases m <;> decide +revert +kernel

theorem finite (m : Layout) (s : State) (j : Int) (h : j< -9 ∨ 9<j) :
    row m s j=false := by
  rw [row]
  split
  · rfl
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size m s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def fixed : Layout → Nat
  | .short => 7*2^9
  | .store => 0xe81c*8

theorem shape (m : Layout) (s : State) (i : Nat) :
    (packed m s).testBit i =
      if i=0 then s.w else if i=1 then s.z else if i=2 then s.y
      else if -9+↑i=control m then s.a else (fixed m).testBit i := by
  by_cases h : i<19
  · have a (m : Layout) (s : State) : ∀ i : Fin 19,
        (packed m s).testBit i.val =
        if i.val=0 then s.w else if i.val=1 then s.z else if i.val=2 then s.y
        else if -9+↑i.val=control m then s.a else (fixed m).testBit i.val := by
      obtain ⟨u,v,w,z⟩ := s
      cases m <;> decide +revert +kernel
    exact a _ _ ⟨i,h⟩
  have k : fixed m<2^19 := by cases m <;> decide
  have v := Nat.pow_le_pow_right (by decide : 0<2) (show 19≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size m s) v),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k v)]
  cases m <;> simp (disch := omega) only [control,if_neg]

theorem Ready.fields (h : Ready m s x) :
    x (control m)=s.a ∧ x (-7)=s.y ∧ x (-8)=s.z ∧ x (-9)=s.w := by
  have k := h
  unfold Ready Suffix at k
  have u := k (if m=Layout.short then 4 else 3)
  have v := k 2
  have w := k 1
  have z := k 0
  rw [shape] at u v w z
  cases m <;> exact ⟨u.symm,v.symm,w.symm,z.symm⟩

theorem Ready.data (h : Ready m s x) :
    x (chosen s.a)=s.selected ∧ x (chosen (!s.a))=s.other := by
  obtain ⟨_,v,w,_⟩ := h.fields
  cases e : s.a <;> simp [State.selected,State.other,chosen,e,v,w]

private theorem table (m : Layout) (s : State) :
    evolve (packed m s) (ticks m)=packed m (advance m s) ∧
    (evolve (packed m s) (lag m s)).testBit 0=(s.w ^^ s.other) := by
  obtain ⟨a,y,z,w⟩ := s
  cases m <;> decide +revert +kernel

theorem Ready.step (h : Ready m s x) : Ready m (advance m s) (frame x (ticks m)) := by
  have k := (show Suffix x (-9) (packed m s) from h).after (ticks m)
  rw [(table _ _).1] at k
  intro i
  rw [k,frame,show -9+↑(ticks m)+↑i= -9+↑i+↑(ticks m) by omega]

/-- The accumulator reads the operand *other* than the one being
changed on the current round. -/
theorem Ready.read (h : Ready m s x) :
    frame x (lag m s) (-9)=(x (-9) ^^ x (chosen (!s.a))) := by
  have k := (show Suffix x (-9) (packed m s) from h).after (lag m s) 0
  rw [(table _ _).2,Int.natCast_zero,Int.add_zero] at k
  rw [h.fields.2.2.2,h.data.2]
  exact k.symm

theorem Ready.forever (h : Ready m s x) (n : Nat) :
    Ready m (runState m s n) (frame x (ticks m*n)) := by
  induction n with
  | zero => rwa [Nat.mul_zero,origin,runState]
  | succ n ih => rw [Nat.mul_succ,add,runState];exact ih.step

/-- A literal selector controls which one of the two arbitrary physical
records changes. The other record returns at the same tick. -/
theorem Ready.write (h : Ready m s x) :
    let r := frame x (ticks m)
    let j := chosen (x (control m))
    let k := chosen (!x (control m))
    r (control m)=(!x (control m)) ∧ r j=(!x j) ∧ r k=x k := by
  obtain ⟨a,y,z,_⟩ := h.fields
  obtain ⟨b,u,v,_⟩ := h.step.fields
  dsimp only
  rw [a,b]
  cases e : s.a <;> simp [advance,chosen,e,u,v,y,z]

/-- The next read consumes the previously written value. Its ray
and the preserved neighbor exchange roles every round. -/
theorem Ready.consume (h : Ready m s x) :
    let y := frame x (ticks m)
    let j := chosen (x (control m))
    frame x (ticks m+lag m (advance m s)) (-9)=(y (-9) ^^ y j) ∧
    y j=(!x j) ∧ y (chosen (!x (control m)))=x (chosen (!x (control m))) := by
  refine ⟨?_,h.write.2⟩
  dsimp only
  rw [add,h.step.read,h.fields.1,show (!(advance m s).a)=s.a by simp [advance]]

/-- For the persistent layout the common read time is the end of
the second sweep, and the new accumulator remains in the register. -/
theorem stored (h : Ready .store s x) :
    Ready .store (advance .store (advance .store s)) (frame x 64) ∧
    frame x 64 (-9)=(frame x 32 (-9) ^^ frame x 32 (chosen (x (-6)))) := by
  exact ⟨h.forever 2,h.consume.1⟩

end Rule30.HeadChoice
