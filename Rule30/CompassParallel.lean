import Rule30.Quad.Rising
import Rule30.CompassSilence
import Rule30.Locality

/-!
Sparse, simultaneous readback. At a sequence of visits to a stationary
scanner, every preceding selected visit has its own physical copy on
the current row. We use periodicity only on right-going rays. Nothing
requires a temporal period at a fixed site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Parallel
open Quad.Remote.Store (Same view view_run)
open Quad.Rising (Bounded travel)
open Ruler

/-- The index of the nth selected pass, counting from zero. -/
def visit (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => visit r k + Quad.Rising.delay (r+2634*visit r k+4097)

def time (r k : Nat) := 2634 * visit r k
def offset (r k i : Nat) := time r k - time r i
def place (r k i : Nat) (p : Int) := ↑(offset r k i) + p

variable {i j k r : Nat} {x : Row}

theorem later (r k : Nat) : visit r k < visit r (k+1) := by
  rw [visit]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide : 0<2))

theorem strict (r : Nat) (h : i<k) : visit r i < visit r k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i
      apply later
    exact Nat.lt_trans (ih (by omega)) (later r k)

theorem mono (r : Nat) (h : i≤k) : time r i ≤ time r k := by
  by_cases e : i=k
  · subst i
    exact Nat.le_refl _
  have a := strict (i:=i) (k:=k) r (by omega)
  unfold time
  omega

theorem apart (h : i<j) (l : j≤k) (p : Int) :
    place r k j p + 2634 ≤ place r k i p := by
  have a := strict r h
  have b := mono r l
  unfold place offset
  unfold time at *
  omega

private theorem clock (r k : Nat) :
    time r (k+1) = time r k + Quad.Rising.delay (r+time r k+4097)*2634 := by
  unfold time
  rw [visit,Nat.mul_add,Nat.mul_comm 2634 (Quad.Rising.delay _)]

theorem copied (h : Bounded x r) (l : i≤k) :
    Same (Quad.Rising.shift (run x (time r k)) (offset r k i))
      (run x (time r i)) (-4096) := by
  induction k with
  | zero =>
    rw [show i=0 by omega,offset,Nat.sub_self]
    intro u _
    simp [Quad.Rising.shift,view]
  | succ k ih =>
    by_cases e : i=k+1
    · subst i
      rw [offset,Nat.sub_self]
      intro u _
      simp [Quad.Rising.shift,view]
    have a : i≤k := by omega
    have b := mono r a
    have c : Bounded (run x (time r k)) (r+time r i+offset r k i) := by
      rw [show r+time r i+offset r k i=r+time r k by unfold offset;omega]
      exact h.after _
    have d := travel (m:=r+time r k+4097) (ih a) c (by omega) 2634
    rw [←run_add,←clock,show offset r k i+Quad.Rising.delay (r+time r k+4097)*2634=
      offset r (k+1) i by unfold offset;rw [clock];omega] at d
    exact d


theorem read (h : Bounded x r) (l : i≤k) (t : Nat) (p : Int)
    (lo : -4096+(t:Int)≤p) :
    run x (time r k+t) (place r k i p) = run x (time r i+t) p := by
  rw [run_add,run_add]
  exact Quad.Rising.onward (copied h l) t p lo

def bank (x : Row) (r k : Nat) := run x (time r k + 953)

variable {w : Nat} {p : Program}

theorem recorded (h : Bounded x r) (l : i≤k) (a : At p w (visit r i) x) :
    bank x r k (place r k i 296) = answer p (startWord w) (visit r i) := by
  rw [bank,read h l 953 _ (by decide)]
  exact a.observe.2.2.2.2.2.1

theorem loaded (h : Bounded x r) (l : i≤k) (a : At p w (visit r i) x) :
    run (bank x r k) 838 (place r k i 150) = (!answer p (startWord w) (visit r i)) := by
  rw [bank,←run_add,Nat.add_assoc,read h l (953+838) _ (by decide)]
  exact a.observe.2.2.2.2.2.2

/-- A whole row can replace any subset of the simultaneous answers.
    For each port we specify only its own incoming cone. -/
def Incoming (x y : Row) (r k i : Nat) (b : Bool) :=
  ∀ j : Int, -688 ≤ j → j ≤ 988 →
    y (place r k i j) = if j=296 then b else bank x r k (place r k i j)

variable {y : Row} {v : Bool}

theorem Incoming.load (h : Bounded x r) (l : i≤k)
    (a : At p w (visit r i) x) (e : Incoming x y r k i v) :
    run y 838 (place r k i 150) = (!v) := by
  let z := applyBit (run x (time r i+953)) 296 v
  have q : run (view y (offset r k i)) 838 150 = run z 838 150 := by
    apply light_cone
    intro j lo hi
    have u := e j (by omega) (by omega)
    rw [bank,read h l 953 _ (by omega)] at u
    exact u
  rw [view_run] at q
  obtain ⟨⟨u,t⟩,_⟩ := a
  have prep := t.left
  rw [epoch,←run_add] at prep
  have c := (boot_test (j:=296) prep v).gate.2.1
  have b : decide (v.toNat=0) = (!v) := by cases v <;> decide
  exact q.trans (c.trans b)


theorem disjoint (li : i≤k) (lj : j≤k) (ne : i≠j)
    (u : Int) (lo : -688≤u) (hi : u≤988) :
    place r k i u ≠ place r k j 296 := by
  rcases Nat.lt_or_gt_of_ne ne with a | a
  · have b := apart (r:=r) a lj 0
    unfold place at *
    omega
  have b := apart (r:=r) a li 0
  unfold place at *
  omega

/-- A diagnostic copy, after overwriting ports 0 through n−1. -/
def writeMany (x : Row) (r k : Nat) (b : Nat → Bool) : Nat → Row
  | 0 => bank x r k
  | n+1 => applyBit (writeMany x r k b n) (place r k n 296) (b n)

theorem writeMany_spec (x : Row) (b : Nat → Bool) (l : i≤k) {n : Nat} (le : n≤k+1)
    (u : Int) (lo : -688≤u) (hi : u≤988) :
    writeMany x r k b n (place r k i u) =
      if i<n ∧ u=296 then b i else bank x r k (place r k i u) := by
  induction n with
  | zero => simp [writeMany]
  | succ n ih =>
    rw [writeMany,applyBit,ih (by omega)]
    by_cases h : i=n
    · subst n
      unfold place
      simp
    rw [if_neg (disjoint l (by omega) h _ lo hi)]
    simp only [show i<n+1 ↔ i<n by omega]

theorem parallel (h : Bounded x r) (l : i≤k) (a : At p w (visit r i) x)
    (b : Nat → Bool) :
    run (writeMany x r k b (k+1)) 838 (place r k i 150) = (!b i) := by
  apply Incoming.load h l a
  intro u lo hi
  rw [writeMany_spec _ _ l (Nat.le_refl _) _ lo hi]
  simp [show i<k+1 by omega]

/-- Compile only selected pass numbers. This is a finite list of
    instructions, including all the intervening sample commands. -/
def instructions (r : Nat) (b : Nat → Bool) : Nat → Program
  | 0 => fun _ => sample
  | n+1 => fun t => if t=visit r n then set (b n) else instructions r b n t

theorem instructions_at (r : Nat) (b : Nat → Bool) (h : i<k) :
    instructions r b k (visit r i) = set (b i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [instructions]
    by_cases e : i=k
    · subst i
      simp
    simp only [if_neg (Nat.ne_of_lt (strict r (show i<k by omega))),ih (by omega)]


/-- This row depends on only b(0),...,b(k). It uses the ordinary
    period-101 stock at its original phase and the blank right tail. -/
def initial (k : Nat) (b : Nat → Bool) :=
  short (instructions 202 b (k+1)) (visit 202 k+1) 0

theorem left (k : Nat) (b : Nat → Bool) (j : Int)
    (lo : j < -340-65850*(visit 202 k+1 : Nat)) :
    initial k b j=stock 0 j :=
  short_left _ _ _ j lo

theorem right (k : Nat) (b : Nat → Bool) : Bounded (initial k b) 202 := by
  intro j hj
  apply short_right
  rw [Nat.log2_zero]
  omega

theorem many (b : Nat → Bool) (l : i≤k) :
    let x := initial k b
    let y := bank x 202 k
    bank x 202 i 296 = b i ∧
    y (place 202 k i 296) = b i ∧
    run y 838 (place 202 k i 150) = (!b i) ∧
    ∀ d, run (writeMany x 202 k d (k+1)) 838 (place 202 k i 150) = (!d i) := by
  let q := instructions 202 b (k+1)
  have le : visit 202 i < visit 202 k+1 := by
    have := mono 202 l
    unfold time at this
    omega
  have a := short_active q 0 le
  have e : answer q (startWord 0) (visit 202 i)=b i := by
    unfold answer
    rw [show q (visit 202 i) = set (b i) from instructions_at 202 _ (by omega)]
    rfl
  have h := right k b
  exact ⟨a.observe.2.2.2.2.2.1.trans e,(recorded h l a).trans e,
    (loaded h l a).trans (congrArg Bool.not e),parallel h l a⟩


/-- One initial row independent of k. For a fixed ultimately periodic
    p, Write.Cyclic.exterior supplies a fixed ultimately periodic left
    side. The old answers now come from the trajectory itself. -/
theorem growing (p : Program) (w : Nat) (l : i≤k) :
    let x := start (tape p 0) w
    let s := w.log2 + 202
    let y := bank x s k
    let b := bank x s i 296
    y (place s k i 296) = b ∧
    run y 838 (place s k i 150) = (!b) ∧
    ∀ d, run (writeMany x s k d (k+1)) 838 (place s k i 150) = (!d i) := by
  let x := start (tape p 0) w
  let s := w.log2 + 202
  have b : Bounded x s := by
    intro j hj
    unfold s at hj
    rw [show x=start (tape p 0) w by rfl,start,if_neg (by omega),input,seed,if_neg (by omega)]
    exact Watched.short w _ (by omega)
  have a := infinite p w (visit s i)
  have e : bank x s i 296=answer p (startWord w) (visit s i) := a.observe.2.2.2.2.2.1
  exact ⟨(recorded b l a).trans e.symm,(loaded b l a).trans (congrArg Bool.not e.symm),
    parallel b l a⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Parallel
