import Rule30.HiddenTileTwigChain

/-! A constant control makes the next generated occupancy the
exclusive-or of the last two. An occupied writer or child veto
changes the next symbol and infinitely many later symbols. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer)

def xorRules : Rules := fun _ a b => a ^^ b
def rhythm := compile xorRules
def rotate := step (xorRules 0)

theorem orderThree : ∀i,rotate (rotate (rotate i))=i := by decide +kernel

theorem three (n : Nat) (i : Slot) (k : Nat) :
    state rhythm n i (k+3)=state rhythm n i k := by
  rw [state,state,state]
  exact orderThree _

theorem reduced (n : Nat) (i : Slot) (k : Nat) :
    state rhythm n i k=state rhythm n i (k%3) := by
  have t (m : Nat) : state rhythm n i (k%3+3*m)=state rhythm n i (k%3) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,three,ih]
  exact (congrArg (state rhythm n i) (Nat.mod_add_div k 3).symm).trans (t _)

def effect (n m : Nat) (b : Bool) (a : Bool) :=
  older (state rhythm n (rotate (pair a b)) m)

theorem response (n m : Nat) (b : Bool) :
    (effect n m b true ^^ effect n m b false)=decide (m%3≠1) := by
  rw [effect,effect,reduced n _ m,reduced n _ m]
  have l : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases l with h|h|h <;> rw [h] <;> cases b <;>
    simp only [state,rhythm,compile,xorRules,rotate,step,Willow.pair.left,Willow.pair.right] <;> decide

variable {x : Row} {n k d j : Nat} {i : Slot}

theorem rhythm.fixed : Repeats rhythm 0 1 := ⟨by decide,fun _ _ => rfl⟩

private theorem law (y : Row) (t : Nat) (a b : Bool) (h : Raw y (xorRules t a b)) : Raw y (a ^^ b) := h

theorem Aligned.xor (g : Aligned x (supply rhythm) n i) (k : Nat) :
    Raw (window x (k+2)) (symbol x (k+1) ^^ symbol x k) := by
  have c := Aligned.unbounded (r:=xorRules) (n:=n) (x:=x) (i:=i) g k
  exact law _ _ _ _ c

theorem Aligned.influence (g : Aligned x (supply rhythm) n i) (a : marked x k)
    (s : Strike d j) (m : Nat) :
    (symbol x (k+1+m) ^^ Cedar.result (editedWindow x k d j (k+1+m)))=decide (m%3≠1) := by
  have u := unlimited rhythm n (k+1)
  have v := unlimited rhythm (n+k+1) (m+1)
  have b := (g.changed u a s).command v
  have c := (g.after u).command v
  have e : state rhythm n i k=pair true (newer (state rhythm n i k)) := by
    rw [←(g.command u).2.2.2.mp a,pair.restore]
  have w : state rhythm n i (k+1)=rotate (pair true (newer (state rhythm n i k))) :=
    congrArg rotate e
  rw [newWindow _ _ _ _ _ s] at b
  rw [w] at c
  have t : window x (k+1+m)=window (orbit x (k+1)) m := by rw [window,orbit.add];rfl
  rw [symbol,t,c.2.2.1,b.2.2.1]
  exact response _ _ _

theorem infinite :
    ∃e : Encoding,∀w,
      Aligned (e.row w) (supply rhythm) 0 (input w) ∧
      (∀k,Raw (window (e.row w) (k+2)) (symbol (e.row w) (k+1) ^^ symbol (e.row w) k)) ∧
      ∀k d j,marked (e.row w) k → Strike d j → ∀m,
      (symbol (e.row w) (k+1+m) ^^ Cedar.result (editedWindow (e.row w) k d j (k+1+m)))=
        decide (m%3≠1) := by
  obtain ⟨a,d,l,_,g⟩ := recurring rhythm.fixed
  exact ⟨install rhythm a d l,fun w => ⟨g w,(g w).xor,fun _ _ _ => (g w).influence⟩⟩

end Rule30.HiddenTile.Twig
