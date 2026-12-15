import Rule30.TwoCompareClock

/-!
A two-counter instruction program for equality with infinite growth
on rejection. The X and Y tests take their branches from consecutive
values of the same physical cell. No lookahead, reset or edit is used.
This particular table has predictable dates, used by its compiler.
-/
namespace Rule30.Two.Compare
open Double
open Double.Mask (Table)

inductive PC where
  | x | y | check | growX | growY | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .x => .decX .y .check
  | .y => .decY .x .growY
  | .check => .decY .growX .stop
  | .growX => .incX .growX
  | .growY => .incY .growY
  | .stop => .halt

/-- Only the check and stop labels have entry preconditions. -/
def legal (s : Config PC) :=
  match s.pc with
  | .check => s.x=0
  | .stop => s.x=0 ∧ s.y=0
  | _ => True

/-- Dates in the two signed coordinates and an offset in ticks.
The growth states use the difference to preserve the register that
is no longer being changed. -/
def row (m : Table) (s : Config PC) : Row :=
  match s.pc with
  | .x => phase m s.x s.y (-7)
  | .y => phase m (s.x+1) s.y (-6)
  | .check => phase m 0 s.y (-6)
  | .growX => phase m (-↑s.x) (↑s.y+1-↑s.x) 0
  | .growY => phase m (↑s.x+1-↑s.y) (-↑s.y) 0
  | .stop => phase m 0 0 0

/-- A single cell, observed on the current row, suffices to follow
the control flow. The boolean is high for zero. -/
def follow (pc : PC) (v : Bool) : PC × Nat :=
  match pc with
  | .x => (if v then .check else .y,1)
  | .y => if v then (.growY,6) else (.x,2047)
  | .check => (if v then .stop else .growX,6)
  | .growX => (.growX,2048)
  | .growY => (.growY,2048)
  | .stop => (.stop,0)

variable (m : Table)

theorem live (s : Config PC) :
    let x := row m s
    match program s.pc with
    | .decX _ _ => x 0=decide (s.x=0)
    | .decY _ _ => x 0=decide (s.y=0)
    | _ => True := by
  rcases s with ⟨pc,x,y⟩
  cases pc with
  | x => exact (tests m x y).1
  | y => exact (tests m (x+1) y).2
  | check => exact (tests m 0 y).2
  | _ => trivial

def Next (s : Config PC) (u : PC × Nat) :=
  u.1=(step program s).pc ∧ 0<u.2 ∧ legal (step program s) ∧
  run (row m s) u.2=row m (step program s) ∧
  ∀ t<u.2, ¬both.fires (run (row m s) t)

private theorem move (x y : Nat) :
    Next m ⟨.x,x,y⟩ (follow .x (row m ⟨.x,x,y⟩ 0)) := by
  rw [(show row m ⟨.x,x,y⟩ 0=decide (x=0) from (tests m x y).1)]
  cases x with
  | zero =>
    change Next m ⟨.x,0,y⟩ (.check,1)
    refine ⟨rfl,by decide,rfl,?_,?_⟩
    · exact phase_after m 0 y (-7) 1
    intro t h
    change ¬both.fires (run (phase m 0 y (-7)) t)
    rw [phase_after,fires];omega
  | succ x =>
    change Next m ⟨.x,x+1,y⟩ (.y,1)
    refine ⟨rfl,by decide,trivial,?_,?_⟩
    · exact phase_after m (x+1) y (-7) 1
    intro t h
    change ¬both.fires (run (phase m (x+1) y (-7)) t)
    rw [phase_after,fires];omega

private theorem second (x y : Nat) :
    Next m ⟨.y,x,y⟩ (follow .y (row m ⟨.y,x,y⟩ 0)) := by
  rw [(show row m ⟨.y,x,y⟩ 0=decide (y=0) from (tests m (x+1) y).2)]
  cases y with
  | zero =>
    change Next m ⟨.y,x,0⟩ (.growY,6)
    refine ⟨rfl,by decide,trivial,?_,?_⟩
    · change run (phase m (x+1) 0 (-6)) 6=phase m (↑x+1-↑(0:Nat)) (-↑(0:Nat)) 0
      rw [phase_after];simp
    intro t h
    change ¬both.fires (run (phase m (x+1) 0 (-6)) t)
    rw [phase_after,fires];omega
  | succ y =>
    change Next m ⟨.y,x,y+1⟩ (.x,2047)
    refine ⟨rfl,by decide,trivial,?_,?_⟩
    · change run (phase m (x+1) (y+1) (-6)) 2047=phase m x y (-7)
      rw [phase_after,show (-6:Int)+↑(2047:Nat)= -7+2048 by rfl,shift]
      simp
    intro t h
    change ¬both.fires (run (phase m (x+1) (y+1) (-6)) t)
    rw [phase_after,fires];omega

private theorem confirm (y : Nat) :
    Next m ⟨.check,0,y⟩ (follow .check (row m ⟨.check,0,y⟩ 0)) := by
  rw [(show row m ⟨.check,0,y⟩ 0=decide (y=0) from (tests m 0 y).2)]
  cases y with
  | zero =>
    change Next m ⟨.check,0,0⟩ (.stop,6)
    refine ⟨rfl,by decide,⟨rfl,rfl⟩,?_,?_⟩
    · exact phase_after m 0 0 (-6) 6
    intro t h
    change ¬both.fires (run (phase m 0 0 (-6)) t)
    rw [phase_after,fires];omega
  | succ y =>
    change Next m ⟨.check,0,y+1⟩ (.growX,6)
    refine ⟨rfl,by decide,trivial,?_,?_⟩
    · change run (phase m 0 (y+1) (-6)) 6=phase m (-↑(0:Nat)) (↑y+1-↑(0:Nat)) 0
      rw [phase_after];simp
    intro t h
    change ¬both.fires (run (phase m 0 (y+1) (-6)) t)
    rw [phase_after,fires];omega

private theorem grow (i j : Int) (h : i≠j) :
    run (phase m i j 0) 2048=phase m (i-1) (j-1) 0 ∧
    ∀ t<2048, ¬both.fires (run (phase m i j 0) t) := by
  constructor
  · rw [phase_after,show (↑(2048:Nat):Int)=2048 by rfl,shift]
  intro t _
  rw [phase_after,fires]
  omega

theorem instruction (s : Config PC) (h : legal s) (a : ¬stopped program s) :
    Next m s (follow s.pc (row m s 0)) := by
  rcases s with ⟨pc,x,y⟩
  cases pc with
  | x => exact move m x y
  | y => exact second m x y
  | check =>
    change x=0 at h
    subst x
    exact confirm m y
  | stop => exact False.elim (a rfl)
  | growX =>
    obtain ⟨r,q⟩ := grow m (-↑x) (↑y+1-↑x) (by omega)
    rw [show -(x:Int)-1= -↑(x+1:Nat) by omega,
        show ↑y+1-(x:Int)-1=↑y+1-↑(x+1:Nat) by omega] at r
    exact ⟨rfl,show 0<2048 by decide,trivial,r,q⟩
  | growY =>
    obtain ⟨r,q⟩ := grow m (↑x+1-↑y) (-↑y) (by omega)
    rw [show -(y:Int)-1= -↑(y+1:Nat) by omega,
        show ↑x+1-(y:Int)-1=↑x+1-↑(y+1:Nat) by omega] at r
    exact ⟨rfl,show 0<2048 by decide,trivial,r,q⟩

theorem halt_signal (s : Config PC) (h : stopped program s) : both.fires (row m s) := by
  have e : s.pc=.stop := by unfold stopped program at h;split at h <;> simp_all
  rw [row,e]
  exact (fires ..).mpr (by decide)

def simulation : Realizes program both where
  Rel s x := legal s ∧ x=row m s
  finish := by
    rintro s _ ⟨_,rfl⟩ h
    exact ⟨0,halt_signal _ _ h⟩
  advance := by
    rintro s _ ⟨l,rfl⟩ h
    obtain ⟨_,p,n,e,q⟩ := instruction m s l h
    exact ⟨_,p,⟨n,e⟩,q⟩

theorem exact_time (x y t : Nat) :
    both.fires (run (row m ⟨.x,x,y⟩) t) ↔ t=7+2048*x ∧ x=y := by
  change both.fires (run (phase m x y (-7)) t) ↔ _
  rw [phase_after,fires];omega

theorem equality (x y : Nat) : Halts (step program) (stopped program) ⟨.x,x,y⟩ ↔ x=y := by
  rw [(simulation Mask.base).correct (c:=⟨.x,x,y⟩) (x:=row Mask.base ⟨.x,x,y⟩) ⟨trivial,rfl⟩]
  simp [Detector.eventually,exact_time]

end Rule30.Two.Compare
