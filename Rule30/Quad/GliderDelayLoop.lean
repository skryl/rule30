import Rule30.Quad.GliderDelayGuard

/-!
After a match, the marker and the already scanned records make the
recurring right side of a train. Read and rewrite need no intervention
even if the payload bit at the selected ray is independently supplied.
-/
namespace Rule30.Quad.Glider.Delay
open Ruler
open HeadContact (Train Reaches probe write)

def base (w : List Bool) := Courier.paste (arrive w Hidden.blank) Hidden.blank 0

theorem baseHigh (w : List Bool) (u : Row) (j : Int) (hi : j≥0) :
    base w j=arrive w u j := by
  rw [base,Courier.paste,if_neg (by omega)]
  apply same (a:=0) _ _ j hi
  intro r hr
  rw [start,start,if_neg (by omega),if_neg (by omega)]

def controller (w : List Bool) : Train where
  seed := base w
  period := period w.length 0
  site := 0
  active := Nat.two_pow_pos _
  start := by
    constructor
    · rw [baseHigh w Hidden.blank _ (by decide),source]
    intro j hj
    rw [base,Courier.paste,if_pos hj]
    rfl
  ready := by
    intro j hj
    rw [same (baseHigh w Hidden.blank) _ _ hj,baseHigh w Hidden.blank _ hj]
    have a := repeats w Hidden.blank 0 1 (elapsed w) j (by omega)
    rw [Nat.mul_one,add] at a
    exact a

def depth (w : List Bool) (i : Nat) := (controller w).distance i

theorem spacing (w : List Bool) (i : Nat) :
    (controller w).spacing i=period w.length i := by
  change period w.length 0*2^i=period w.length i
  rw [period,period,Nat.add_zero,Nat.pow_add]

theorem depth_bounds (w : List Bool) (i : Nat) :
    i<depth w i ∧ depth w i<2*period w.length i := by
  rw [←spacing]
  exact (controller w).bounds i

theorem depth_grows (w : List Bool) {i j : Nat} (lt : i<j) :
    depth w i<depth w j := (controller w).increasing lt

theorem location (w : List Bool) (i : Nat) : (controller w).ray i=-(depth w i:Int) := by
  change (0:Int)-↑(depth w i)=_
  rw [Int.zero_sub]

variable {w : List Bool} {k B i : Nat} {b : Bool} {v : Row}

theorem armed (ok : count w=k) (room : depth w i≤B) (b : Bool) (v : Row) :
    (controller w).Armed i (launch w k B b v) := by
  intro j hj
  rw [location] at hj
  change launch w k B b v j=base w j
  by_cases h : j≥0
  · exact (baseHigh w _ _ h).symm
  change arrive w (prepare w.length k B (cell B b) v) j=_
  rw [load ok B _ _ _ (by omega) (by omega),cell,if_neg (by omega),
    base,Courier.paste,if_pos (by omega)]
  rfl

/-- These are actual sites of the ordinary orbit, including the
parity-dependent read convention in HeadContact.probe. -/
structure Cycle (w : List Bool) (k B : Nat) (b : Bool) (v : Row)
    (i r d : Nat) (z : Bool) : Prop where
  reach : Reaches (visit w k B b v i r) 0 d
  read : probe (visit w k B b v i r) 0 d=z
  written : write (visit w k B b v i r) 0 d=(!z)
  reused : probe (visit w k B b v i (r+1)) 0 d=write (visit w k B b v i r) 0 d
  restored : ∀ j> -(d:Int),visit w k B b v i r j=launch w k B b v j

theorem loop (ok : count w=k) (room : depth w i≤B) (b : Bool) (v : Row) (r : Nat) :
    Cycle w k B b v i r (depth w i)
      (cell B b (-(depth w i:Int)) ^^ decide (r%2=1)) := by
  have ready := armed ok room b v
  have pos := (depth_bounds w i).1
  have old : launch w k B b v ((controller w).ray i)=cell B b (-(depth w i:Int)) := by
    rw [location]
    exact load ok B (cell B b) v _ (by omega) (by omega)
  have later := ready.always r
  have bit := ready.forever r
  rw [old,spacing] at bit
  rw [spacing] at later
  have both := later.cycle
  rw [spacing] at both
  have read : probe (visit w k B b v i r) 0 (depth w i)=
      (cell B b (-(depth w i:Int)) ^^ decide (r%2=1)) := bit
  refine ⟨later.reaches,read,?_,?_,?_⟩
  · rw [←read]
    exact both.2.2
  · rw [visit,visit,Nat.mul_succ,add]
    exact both.2.1
  · intro j hj
    rw [←location] at hj
    exact (later _ hj).trans (ready _ hj).symm

/-- Replace the write in a separate diagnostic and leave everything
above it alone. The next read follows that replacement, whatever
happens to deeper cells. -/
theorem substitute (ok : count w=k) (room : depth w i≤B) (b : Bool) (v : Row)
    (r : Nat) (y : Row)
    (sameRight : ∀ j> -(depth w i:Int),y j=frame (visit w k B b v i r)
      ((depth w i+1)/2) j) :
    probe (frame y (period w.length i-(depth w i+1)/2)) 0 (depth w i)=y (-(depth w i:Int)) := by
  have h := (armed ok room b v).always r
  rw [spacing] at h
  rw [←location] at sameRight
  have a := (h.transfer sameRight).2
  rw [spacing,location] at a
  exact a

end Rule30.Quad.Glider.Delay
