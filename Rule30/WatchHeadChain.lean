import Rule30.WatchHeadZero
import Rule30.Simulation

/-!
A list of conditional writes. Each result supplies the physical enable
of the next gate. At every transition all the unread target and field
bits are simultaneously present on their original rays.
-/
namespace Rule30.HeadBoundary

abbrev Program := List Gate

def tape : Program → List Bool
  | [] => []
  | g::gs => g.pad (tape gs)

def compute : Program → Bool → Bool
  | [],d => d
  | g::gs,d => compute gs (g.eval d)

/-- Elapsed time to reach the suffix vs after doing us. -/
def elapsed : Program → Program → Nat
  | [],_ => 0
  | g::gs,vs => g.wait (tape (gs++vs)) + elapsed gs vs

theorem schedule (us vs : Program) :
    (tape (us++vs)).length=(tape vs).length+2*elapsed us vs := by
  induction us with
  | nil => simp [elapsed]
  | cons g gs ih => rw [List.cons_append,tape,Gate.length,Gate.bound,elapsed,ih];omega

variable {x : Row} {d : Bool} {g : Gate} {us vs : Program}

theorem execute (h : Holds x (tape (us++vs)++[d])) :
    Holds (rays x (elapsed us vs)) (tape vs++[compute us d]) := by
  induction us generalizing x d with
  | nil => simpa [elapsed,rays_zero,compute] using h
  | cons g gs ih =>
    rw [elapsed,rays_add,compute]
    exact ih (Gate.written (g:=g) (u:=tape (gs++vs)) h)

/-- The enable cell, restored target and its actual new value are named
without an observer setting any cells during the computation. -/
theorem transfer (h : Holds x (tape (us++g::vs)++[d])) :
    let z := rays x (elapsed us (g::vs))
    let i := (tape vs).length
    let t := g.wait (tape vs)
    let e := i+2*t
    z ↑e=compute us d ∧ z ↑i=g.target ∧
      rays z t ↑i=(z ↑i ^^ (z ↑e && !g.field.any id)) ∧
      Holds (rays z t) (tape vs) := by
  have r := execute h
  have f := r.top
  rw [tape,Gate.length,Gate.bound] at f
  have b : Holds (rays x (elapsed us (g::vs)))
      (tape vs++(g.target::false::g.field)) := r.take.take
  have a : rays x (elapsed us (g::vs)) ↑(tape vs).length=g.target := by
    simpa using b.after 0 (by simp)
  have w := Gate.written (g:=g) (u:=tape vs) r
  dsimp only
  rw [f,a]
  exact ⟨rfl,rfl,w.top,w.take⟩

def encoding : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := w

def seed (gs : Program) (d : Bool) := encoding.row (tape gs++[d])

theorem ready (gs : Program) (d : Bool) : Holds (seed gs d) (tape gs++[d]) := by
  intro i hi
  rw [seed,Encoding.row]
  dsimp only [encoding]
  rw [if_neg (by omega),Int.sub_zero,Int.toNat_ofNat,dif_pos hi]
  rfl

theorem outside (gs : Program) (d : Bool) (j : Int)
    (h : ↑(tape gs++[d]).length≤j) : seed gs d j=false := by
  rw [seed,Encoding.row]
  dsimp only [encoding]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

def period (gs : Program) := power ((tape gs).length+1)

theorem repeating (gs : Program) (d : Bool) (k : Nat) :
    Holds (rays (seed gs d) (k*period gs)) (tape gs++[d]) := by
  induction k with
  | zero => rw [Nat.zero_mul,rays_zero];exact ready _ _
  | succ k ih =>
    intro i hi
    have f : ∀ j : Int, 0+↑((tape gs).length+1:Nat)≤j → seed gs d j=false :=
      fun j h => outside _ _ _ (by simp;omega)
    rw [Nat.succ_mul,rays,period,returns _ f _ _ (by omega)]
    exact ih _ hi

/-- The same ordinary orbit runs every stage on every whole-row return
of the relevant finite suffix. This is a reset to the initial data. -/
theorem recurring (us vs : Program) (d : Bool) (k : Nat) :
    let gs := us++vs
    Holds (rays (seed gs d) (k*period gs+elapsed us vs)) (tape vs++[compute us d]) := by
  dsimp only
  rw [rays_add]
  exact execute (repeating _ _ _)

theorem settled (gs : Program) (d : Bool) (k : Nat) :
    let t := k*period gs+elapsed gs []
    run (seed gs d) t ↑t=compute gs d := by
  have a := (recurring gs [] d k).top
  simpa [rays,tape] using a

end Rule30.HeadBoundary
