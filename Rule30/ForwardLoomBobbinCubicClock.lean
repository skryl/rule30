import Rule30.ForwardLoomBobbinCubic

/-! Double the available delay by replacing just the two controls and encoding the resulting word in a new wrapper. The center is copied unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

structure Box where
  left : Tape
  right : Tape

def middle (b : Box) (i : Nat) := b.left++zeros i++b.right
def load (b : Box) (i : Nat) := [3]++middle b i++[3,3,3,3]

structure Good (n : Nat) (b : Box) : Prop where
  left : Low b.left
  right : Low b.right
  runs : ∀i,Runs (2*n) (load b i) (pulse i)

def base : Box := ⟨[1],[1,1,1,1]⟩

theorem initial : Good 1 base := by
  have y := low_single 1 (by decide)
  exact ⟨y,y.join (y.join (y.join y)),fun i => (start i).close⟩

def wrap (l r : Tape) : Box := ⟨code l++[1,1,1],[1,1]++code r⟩

theorem wrapped {n : Nat} (l r : Tape)
    (h : ∀i,Runs (2*n) (l++zeros i++r) (pulse i)) : Good (n+1) (wrap l r) := by
  have y := low_single 1 (by decide)
  refine ⟨(recode l).1.join (y.join (y.join y)),(y.join y).join (recode r).1,fun i => ?_⟩
  have a := (((recode l).2.join (center i)).join (recode r).2).close
  have z := a.chain (h i)
  rw [Nat.mul_succ,Nat.add_comm]
  simpa only [load,middle,wrap,List.append_assoc] using z

def wait (b : Box) := wrap ([3]++b.left) (b.right++[3,3,3,3])
def merge (a b : Box) := wrap (load a 1++b.left) (b.right++load a 4)

theorem more {n : Nat} {b : Box} (h : Good n b) : Good (n+1) (wait b) := by
  apply wrapped
  intro i
  simpa only [load,middle,List.append_assoc] using h.runs i

theorem combine {n m : Nat} {a b : Box} (f : Good n a) (g : Good m b) :
    Good (n+m+1) (merge a b) := by
  apply wrapped
  intro i
  have s := ((f.runs 1).append (((g.left.join (low_zero i)).join g.right).keep n)).append
    (f.runs 4)
  have e : Runs (2*n) ((load a 1++b.left)++zeros i++(b.right++load a 4)) (load b i) := by
    rw [show load b i=pulse 1++middle b i++pulse 4 from rfl]
    simpa only [middle,List.append_assoc] using s
  rw [Nat.mul_add]
  exact e.chain (g.runs i)

def clock : Nat → Box
  | 0 => base
  | 1 => wait base
  | k+2 => merge (clock (k/2)) (clock (k-k/2))
termination_by n => n
decreasing_by all_goals omega

theorem good (k : Nat) : Good (k+1) (clock k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [clock];exact initial
    | 1 => rw [clock];exact more initial
    | j+2 =>
      rw [clock,show j+2+1=j/2+1+(j-j/2+1)+1 by omega]
      exact combine (ih _ (by omega)) (ih _ (by omega))

def release (n i : Nat) := match n with
  | 0 => pulse i
  | k+1 => load (clock k) i

theorem releaseAt (n i : Nat) : Runs (2*n) (release n i) (pulse i) := by
  cases n with
  | zero => rfl
  | succ k => exact (good k).runs i

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
