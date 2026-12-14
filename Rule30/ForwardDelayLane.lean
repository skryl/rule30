import Rule30.Ruler

/-!
One sensor. Its origin moves right by one on every tick except
for a pause when it advances to the next ray. Each unlocked slot
compares two raw samples. Once a pair differs, the first sample
is latched through the end of the visit. The row in this model is
the physical environment, never an argument to an equality test.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)

def view (x : Row) (t : Nat) (r : Int) : Row := fun i => frame x t (r+i)

theorem here (x : Row) (t : Nat) (r : Int) :
    view x t r 0=frame x t r := by simp [view]

theorem translated (x : Row) (t u : Nat) (r : Int) (i : Int) :
    run (view x t r) u i=run (frame x t) u (r+i) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,step,step,ih,ih,ih,show r+(i-1)=r+i-1 by omega,
      show r+(i+1)=r+i+1 by omega]

theorem move (x : Row) (t u : Nat) (r s : Int) :
    view (view x t r) u s=view x (t+u) (r+s) := by
  funext i
  change run (view x t r) u (s+i+↑u)=frame x (t+u) (r+s+i)
  rw [translated,Ruler.add]
  change _=run (frame x t) u (r+s+i+↑u)
  rw [show r+(s+i+↑u)=r+s+i+↑u by omega]

theorem along (x : Row) (t u : Nat) (r : Int) :
    frame (view x t r) u=view x (t+u) r := by
  funext i
  have e := congrFun (move x t u r 0) i
  simpa [view] using e

theorem zero (x : Row) (t : Nat) : view x t 0=frame x t := by
  funext i
  simp [view]

structure Port where
  scene : Row
  held : Option Bool

def slot (H : Nat) (p : Port) : Port :=
  match p.held with
  | some bit => ⟨frame p.scene (2*H),some bit⟩
  | none =>
    let b := p.scene 0
    let c := frame p.scene H 0
    ⟨view p.scene (2*H) (-1),if b=c then none else some b⟩

def slots (H : Nat) : Port → Nat → Port
  | p,0 => p
  | p,n+1 => slots H (slot H p) n

/-- In the unlocked case, spend the first H ticks on the current ray.
There is time for exactly one pause in the second interval. -/
theorem crossing (H : Nat) (g : 0<H) (x : Row) (i : Int) :
    frame x H 0=run x H H ∧ (H:Int)≤-1+↑(2*H:Nat) ∧
    (slot H ⟨x,none⟩).scene i=run x (2*H) (-1+i+↑(2*H:Nat)) := by
  refine ⟨by simp [frame],by omega,rfl⟩

theorem locked (H n t : Nat) (x : Row) (r : Int) (b : Bool) :
    slots H ⟨view x t r,some b⟩ n=⟨view x (t+2*H*n) r,some b⟩ := by
  induction n generalizing t with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots,slot,along,ih,Nat.mul_succ]
    rw [show t+2*H+2*H*n=t+(2*H*n+2*H) by omega]

variable {x : Row} {r : Int} {H : Nat}

theorem shifted (g : Rightmost (frame x H) x r) (t : Nat) :
    Rightmost (frame x (t+H)) (frame x t) r := by
  rw [Nat.add_comm t,Ruler.add]
  exact Ruler.front g _

theorem twice (g : Rightmost (frame x H) x r) (t : Nat) :
    frame x (t+2*H) r=frame x t r := by
  rw [show t+2*H=t+H+H by omega,Bool.eq_not_of_ne (shifted g (t+H)).1,
    Bool.eq_not_of_ne (shifted g t).1,Bool.not_not]

theorem repeated (g : Rightmost (frame x H) x r) (t n : Nat) :
    frame x (t+2*H*n) r=frame x t r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,twice g,ih]

/-- The hit is determined by the first unequal pair. Its raw first
bit has the same value it had when the whole visit began. -/
theorem survey (g : Rightmost (frame x H) x r) (t n : Nat) (i : Int)
    (hi : r≤i) (enough : i-r<n) :
    slots H ⟨view x t i,none⟩ n=
      ⟨view x (t+2*H*n) (r-1),some (frame x t r)⟩ := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    rw [slots,slot]
    dsimp only
    rw [along,here,here,move,show i+(-1)=i-1 by omega]
    by_cases e : i=r
    · subst i
      rw [if_neg (Ne.symm (shifted g t).1),locked,Nat.mul_succ]
      rw [show t+2*H+2*H*n=t+(2*H*n+2*H) by omega]
    rw [if_pos ((shifted g t).2 i (by omega)).symm,ih _ _ (by omega) (by omega),
      twice g,Nat.mul_succ,show t+2*H+2*H*n=t+(2*H*n+2*H) by omega]

end Rule30.ForwardDelay
