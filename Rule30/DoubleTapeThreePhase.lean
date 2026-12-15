import Rule30.DoubleTapeStride
import Rule30.Stride

/-!
A stationary trit encoded by three phases of one eastbound marker.
The short secondary reading is part of the invariant. For phases
one and two it records cells that the initial spatial prefix alone
does not force. A single ordinary right lane supplies both readings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt)

abbrev State := Fin 3
def width (q : State) := 2+10*q.val
def age (q : State) := 9*q.val
def span (q : State) := 2+2*q.val
def raw (q : State) := [2,3415,1394519][q.val]!
def held (q : State) := [2,8,35][q.val]!

structure Mode (x : Row) (q : State) : Prop where
  now : Fits x (-2) (width q) (raw q)
  later : Fits (frame x (age q)) (-2) (span q) (held q)

variable {q : State} {x y : Row} {t n : Nat}

def read (x : Row) : State := if x (-2) then if x 7 then 2 else 1 else 0

theorem Mode.readout (h : Mode x q) : read x=q := by
  have a : x (-2)=decide (q≠0) :=
    (h.now 0 (by unfold width;omega)).trans
      ((show ∀ s : State, (raw s).testBit 0=decide (s≠0) by decide +kernel) q)
  rw [read,a]
  by_cases z : q=0
  · simp [z]
  have v (s : State) : s≠0 → 9<width s ∧
      (if (raw s).testBit 9 then (2:State) else 1)=s := by decide +revert +kernel
  rw [decide_eq_true z,if_pos rfl,show x 7=(raw q).testBit 9 from h.now 9 (v q z).1]
  exact (v q z).2

theorem Mode.copy (h : Mode x q) (same : ∀ j≥(-2:Int), y j=x j) : Mode y q := by
  constructor
  · exact fun _ hi => (same _ (by omega)).trans (h.now _ hi)
  exact fun _ hi => (Ruler.same same _ _ (by omega)).trans (h.later _ hi)

def body (t n : Nat) :=
  pack (fun i => stock t (-5+i)) n ||| (17 <<< n)

theorem body_fits (h : Lane .right x t (-5+n)) : Fits x (-5) (n+5) (body t n) := by
  have e : Fits x (-5) n (pack (fun i => stock t (-5+i)) n) := by
    intro i hi
    rw [h.early _ (by omega),pack_bit,decide_eq_true hi,Bool.true_and]
  exact e.join h.2.1.1 (pack_lt _ _)

private theorem raw_check (s : State) :
    let n := 11*s.val
    let v := body (404-s.val) n
    3+width s≤Quick.clear v (n+5) s.val ∧
      LowEq (evolve v s.val >>> 3) (raw s) (width s) := by
  decide +revert +kernel

private theorem held_check (s : State) :
    LowEq (body (404-s.val+10*s.val) (2*s.val) >>> 3) (held s) (span s) := by
  decide +revert +kernel

theorem emerge (h : Lane .right x (404-q.val) (-5+11*(q.val:Int))) :
    Mode (frame x q.val) q := by
  constructor
  · have r := body_fits (n:=11*q.val) (by simpa using h : Lane .right x (404-q.val) _)
    have f := Quick.reveal r q.val
    obtain ⟨l,e⟩ := raw_check q
    intro i hi
    have u := (f (3+i) (by omega)).trans
      (show (evolve (body (404-q.val) (11*q.val)) q.val).testBit (3+i)=_
        by simpa only [Nat.testBit_shiftRight] using e.read i hi :
          (evolve (body (404-q.val) (11*q.val)) q.val).testBit (3+i)=(raw q).testBit i)
    rwa [show (-5:Int)+↑(3+i:Nat)= -2+↑i by omega] at u
  · have a := (h.right q.val).1
    rw [show (-5:Int)+11*q.val-9*q.val= -5+↑(2*q.val:Nat) by omega] at a
    have f := body_fits a
    rw [← Ruler.add,age,show q.val+9*q.val=10*q.val by omega]
    intro i hi
    have e := (held_check q).read _ hi
    rw [Nat.testBit_shiftRight] at e
    have u := (f (3+i) (by unfold span at hi;omega)).trans e
    rwa [show (-5:Int)+↑(3+i:Nat)= -2+↑i by omega] at u

def before (q : State) : Row := fun j =>
  if j< -5+11*(q.val:Int) then stock (404-q.val) j
  else (17:Nat).testBit (j-(-5+11*(q.val:Int))).toNat

def seed (q : State) := frame (before q) q.val

theorem seed_ready (q : State) : Mode (seed q) q := by
  apply emerge
  refine ⟨?_,Stride.head ?_,?_⟩
  · exact (show ∀ s : State, Aligned .right (404-s.val) (-5+11*(s.val:Int)) by
      unfold Aligned;decide +kernel) q
  · intro i hi
    rw [before,if_neg (by omega),show (-5+11*(q.val:Int)+↑i-(-5+11*q.val)).toNat=i by omega]
  intro j hj
  rw [before,if_pos hj,Bool.false_and,Bool.xor_false]

theorem seed_blank (q : State) (j : Int) (hi : 22≤j) : seed q j=false := by
  have z : ∀ i≥j, before q i=(fun _ => false) i := by
    intro i lo
    rw [before,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 17<2^5)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [seed,Ruler.same z _ _ (Int.le_refl _)]
  suffices ∀ n i, frame (fun _ => false) n i=false from this _ _
  intro n
  induction n with
  | zero => intro i;rw [Ruler.origin]
  | succ n ih => intro i;rw [Ruler.add,tick,ih,ih,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
