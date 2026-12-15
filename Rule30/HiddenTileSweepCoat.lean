import Rule30.HiddenTileSirenCode

/-! An extra alternating region absorbs the disturbance from either
comparison result. Even after a report, the next comparison can run
at exactly the same scheduled time as after a pass. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (top Track model Quiet detector)
open Restart (edge Matches gap Bar stripe under)
open Ruler (frame)

def lower (m d : Nat) := edge m-9*↑d
def tone (m d u : Nat) := if (lower m d+↑u)%2=0 then 1 else 2
def coat (m d : Nat) (y : Row) : Row := fun i =>
  if i<lower m d then under (tone m d) (edge m) (9*d) (model m y) i else stripe i

def Reach (x : Row) (t m d : Nat) (y : Row) :=
  ∀ i : Int, i< -2*(↑d:Int) → run x t i=coat m d y i

variable {x y : Row} {t m d n : Nat}

theorem Reach.bar (a : Reach x t m d y) : Bar x t (lower m d) (-2*↑d-2) := by
  intro i lo hi
  rw [a _ (by omega),coat,if_neg (by omega)]
  rfl

theorem Reach.protect (a : Reach x t m d y) (n : Nat) (l : n≤d) :
    Bar x (t+9*n) (lower m d+9*↑n) (-2*↑d-2+2*↑n) := by
  induction n with
  | zero => simpa using a.bar
  | succ n ih =>
    have g := (ih (by omega)).grow (by omega) (by
      have h := (Restart.margins m).2
      unfold lower
      omega)
    rw [show t+9*n+9=t+9*(n+1) by omega,
      show lower m d+9*↑n+9=lower m d+9*↑(n+1) by omega,
      show -2*(↑d:Int)-2+2*↑n+2= -2*↑d-2+2*↑(n+1) by omega] at g
    exact g

theorem Reach.clock (a : Reach x t m d y) (u : Nat) (l : u<9*d) :
    Strip (frame x (t+u)) (edge m-↑(9*d)-↑t) 2 (tone m d u) := by
  let n := u/9
  let r := u%9
  have g := (a.protect n (by unfold n;omega)).move (by omega) r
  rw [show t+9*n+r=t+u by unfold n r;omega] at g
  intro i hi
  rw [frame,show edge m-↑(9*d)-↑t+↑i+↑(t+u)=lower m d+↑u+↑i by unfold lower;omega,
    g _ (by unfold n r;omega) (by have h := (Restart.margins m).2;unfold lower n;omega)]
  unfold tone
  rcases show i=0 ∨ i=1 by omega with e|e <;> rw [e] <;> split <;>
    first | rw [decide_eq_true (by omega)];rfl | rw [decide_eq_false (by omega)];rfl

theorem Reach.cleaned (a : Reach x t m d y) :
    Bar x (t+9*d) (edge m) (-2) := by
  have g := a.protect d (by omega)
  rw [show lower m d+9*↑d=edge m by unfold lower;omega,
    show -2*(↑d:Int)-2+2*↑d= -2 by omega] at g
  exact g

theorem Reach.loaded (a : Reach x t m d y) :
    ∀ i, i<edge m → run x (t+9*d) i=model m y i := by
  apply Restart.realized (c:=tone m d) _ a.clock
  intro i hi
  have l := (Restart.margins m).2
  rw [a i (by omega),coat,if_pos (by unfold lower;omega)]

theorem Reach.tracked (a : Reach x t m d y) : Track (run x (t+9*d)) m := by
  have b := a.cleaned
  exact Curtain.belt ⟨fun i l r => b i l (by omega),
    fun i l r => b.move (by decide) 10 i l (by omega)⟩

theorem Reach.restart (a : Reach x t m d y) :
    Matches (run x (t+9*d+gap m)) y m := by
  rw [run_add]
  apply Curtain.arrived a.tracked
  intro i hi
  rw [a.loaded _ hi,model,if_pos hi]

theorem Reach.quiet (a : Reach x t m d y) (q : Quiet y m)
    (l : n<gap m) : ¬detector.fires (run x (t+9*d+n)) := by
  have z := a.restart
  rw [run_add] at z
  intro bad
  by_cases h : -5≤edge m+↑n
  · rw [run_add] at bad
    exact q _ a.tracked z ⟨n,l,h,by unfold Curtain.site;omega,bad⟩
  have b := a.cleaned.move (by decide) n (-5) (by omega) (by decide)
  have r := Curtain.narrow bad 7 (by decide)
  rw [frame,show (-12:Int)-↑(t+9*d+n)+↑(7:Nat)+↑(t+9*d+n)= -5 by omega,b] at r
  exact Bool.false_ne_true r

end Rule30.HiddenTile.Sweep
