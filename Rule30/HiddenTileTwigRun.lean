import Rule30.HiddenTileTwigSame

/-! Each incoming packet produces the current raw input, the
next packet and a new raw symbol exactly one turn later. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer encode)
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)
open Fir (view)

abbrev Feed := Nat → Map
abbrev Supply := Nat → Row
def Initial (p : Supply) (f : Feed) (n : Nat) := LeftEq (p n) (make (f n) (p (n+1)))
def Covers (p : Supply) (f : Feed) (n k : Nat) :=
  ∀u,n≤u → u<n+k → Initial p f u
def Aligned (x : Row) (p : Supply) (n : Nat) (i : Slot) :=
  Held x (p n) (encode i)
def state (f : Feed) (n : Nat) (i : Slot) : Nat → Slot
  | 0 => i
  | k+1 => f (n+k) (state f n i k)
def window (x : Row) (k : Nat) := read (orbit x k)
def marked (x : Row) (k : Nat) := Cedar.occupied (window x k)

variable {x : Row} {p : Supply} {f : Feed} {n k : Nat} {i : Slot}

theorem orbit.zero (x : Row) : orbit x 0=x := by funext j;simp [orbit,view,run]

theorem orbit.add (x : Row) (a b : Nat) : orbit x (a+b)=orbit (orbit x a) b := by
  funext j
  rw [orbit,orbit,orbit,Fir.view_run,←run_add,Nat.mul_add,view,view,view]
  unfold shift
  congr 1;omega

theorem Aligned.turn (g : Aligned x p n i) (h : Initial p f n) :
    Turn x i (f n) (p (n+1)) := ⟨g.base.trans h,g.data⟩

theorem Aligned.advance (g : Aligned x p n i) (h : Initial p f n) :
    Aligned (orbit x 1) p (n+1) (f n i) := (g.turn h).output

theorem Aligned.after (g : Aligned x p n i) (h : Covers p f n k) :
    Aligned (orbit x k) p (n+k) (state f n i k) := by
  induction k with
  | zero => rw [orbit.zero];exact g
  | succ k ih =>
    rw [orbit.add,state]
    exact (ih (fun u l r => h _ l (by omega))).advance (h _ (by omega) (by omega))

theorem Aligned.atTurn (g : Aligned x p n i) (h : Covers p f n (k+1)) :
    Turn (orbit x k) (state f n i k) (f (n+k)) (p (n+k+1)) :=
  (g.after (f:=f) (k:=k) (fun u l r => h _ l (by omega))).turn (h _ (by omega) (by omega))

theorem Aligned.stored (g : Aligned x p n i) (h : Covers p f n k) :
    orbit x k 4=older (state f n i k) ∧ orbit x k 7=newer (state f n i k) :=
  Willow.cells (g.after h)

theorem Aligned.command (g : Aligned x p n i) (h : Covers p f n (k+1)) :
    Spruce.Window (window x k) (older (state f n i k)) ∧
    window x k 29=older (state f n i k) ∧
    Cedar.result (window x k)=older (state f n i k) ∧
    (marked x k ↔ older (state f n i k)=true) :=
  ⟨(g.atTurn h).window,(g.atTurn h).command⟩

theorem pair.restore (i : Slot) : pair (older i) (newer i)=i := by decide +revert

theorem Aligned.incoming (g : Aligned x p n i) (h : Covers p f n (k+1)) :
    let a := Cedar.result (window x k)
    let b := orbit x k 7
    let j := f (n+k) (pair a b)
    orbit x (k+1) 4=older j ∧ orbit x (k+1) 7=newer j := by
  have z := g.stored (f:=f) (k:=k) (fun u l r => h _ l (by omega))
  dsimp only
  rw [(g.command h).2.2.1,z.2,pair.restore]
  exact g.stored h

theorem Aligned.nextWriter (g : Aligned x p n i) (h : Covers p f n (k+2)) :
    let j := f (n+k) (pair (Cedar.result (window x k)) (orbit x k 7))
    Spruce.Window (window x (k+1)) (older j) ∧
      (marked x (k+1) ↔ older j=true) := by
  have z := g.stored (f:=f) (k:=k) (fun u l r => h _ l (by omega))
  have w := g.command (f:=f) (k:=k) (fun u l r => h _ l (by omega))
  dsimp only
  rw [w.2.2.1,z.2,pair.restore]
  exact ⟨(g.command h).1,(g.command h).2.2.2⟩

theorem physical (x : Row) (k : Nat) :
    window x k 29=run x (23509*k+15977) (-15976*↑k-15216) ∧
    Cedar.result (window x k)=run x (23509*k+16075) (-15976*↑k-15123) := by
  rw [window,read.actual,orbit,Fir.view_run,←run_add,Cedar.result,
    Fir.view_run,Fir.view_run,←run_add,duration,shift]
  simp only [view]
  constructor <;> congr 1 <;> omega

end Rule30.HiddenTile.Twig
