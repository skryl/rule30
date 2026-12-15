import Rule30.DoubleTapeQuadSupply

/-!
Five consecutive phases of the stock marker. Every intermediate
ten-tick return supplies an additional certified spatial prefix.
These readings let the packet adapter distinguish the last phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Ruler Receiver.Wave.Dispatch
open Three (body body_fits)
open Two.Feedback

abbrev State := Five.State
abbrev Down := Three.Down

def width (q : State) := [2,12,22,31,41][q.val]!
def raw (q : State) := [2,3415,1394519,1436895063,1455820195671][q.val]!
def atLeg (q : State) (i : Nat) := 10*i-q.val
def lead (q : State) (i : Nat) := 11*q.val-9*i
def value (q : State) (i : Nat) := body (404-q.val+10*i) (lead q i) >>> 3

structure Mode (x : Row) (q : State) : Prop where
  now : Fits x (-2) (width q) (raw q)
  later : ∀ i, 0<i → i≤q.val → Fits (frame x (atLeg q i)) (-2) (lead q i+2) (value q i)

variable {q : State} {x y : Row}

def read (x : Row) : State :=
  if x (-2) then if x 7 then if x 18 then 2 else if x 27 then 4 else 3 else 1 else 0

theorem cases5 (q : State) : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by decide +revert +kernel

theorem Mode.readout (h : Mode x q) : read x=q := by
  have a : x (-2)=(raw q).testBit 0 :=
    h.now 0 ((show ∀ s : State, 0<width s by decide) q)
  have b (l : q≠0) : x 7=(raw q).testBit 9 :=
    h.now 9 ((show ∀ s : State, s≠0 → 9<width s by decide) q l)
  have e (l : 2≤q.val) : x 18=(raw q).testBit 20 :=
    h.now 20 ((show ∀ s : State, 2≤s.val → 20<width s by decide) q l)
  have d (l : 3≤q.val) : x 27=(raw q).testBit 29 :=
    h.now 29 ((show ∀ s : State, 3≤s.val → 29<width s by decide) q l)
  rw [read,a]
  rcases cases5 q with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rw [b (by decide)];rfl
  · rw [b (by decide),e (by decide)];rfl
  · rw [b (by decide),e (by decide),d (by decide)];rfl
  rw [b (by decide),e (by decide),d (by decide)];rfl

theorem Mode.copy (h : Mode x q) (same : ∀ j≥(-2:Int), y j=x j) : Mode y q := by
  constructor
  · exact fun _ hi => (same _ (by omega)).trans (h.now _ hi)
  exact fun i p l _ hi => (Ruler.same same _ _ (by omega)).trans (h.later i p l _ hi)

private theorem raw_check (s : State) :
    let n := 11*s.val
    let v := body (404-s.val) n
    3+width s≤Quick.clear v (n+5) s.val ∧
      LowEq (evolve v s.val >>> 3) (raw s) (width s) := by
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
  intro i p l
  have a := (h.right i).1
  rw [show (-5:Int)+11*q.val-9*i= -5+↑(lead q i) by unfold lead;omega] at a
  have f := body_fits a
  rw [←Ruler.add,show q.val+atLeg q i=10*i by unfold atLeg;omega]
  intro j hj
  have u := f (3+j) (by omega)
  rw [value,Nat.testBit_shiftRight]
  rwa [show (-5:Int)+↑(3+j:Nat)= -2+↑j by omega] at u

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

theorem seed_blank (q : State) (j : Int) (hi : 44≤j) : seed q j=false := by
  have z : ∀ i≥j, before q i=(fun _ => false) i := by
    intro i lo
    rw [before,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 17<2^5)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [seed,Ruler.same z _ _ (Int.le_refl _)]
  suffices ∀ n i, frame (fun _ => false) n i=frame (fun _ => false) 0 i from this _ _
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => intro i;rw [Ruler.add,tick,ih,ih,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
