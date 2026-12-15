import Rule30.HiddenTileTwigEdit

/-! Install an unbounded list of commands on the west. Each
initial site depends on finitely many commands. The initial
two-bit choice occupies a single fixed eight-cell packet. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer encode)
open Two.Feedback.Five (packet)

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => make (f n) (build f (n+1) k)

theorem stable (f : Feed) (n u v : Nat) (i : Int)
    (l : i<0) (a : -i≤39485*↑u) (b : -i≤39485*↑v) :
    build f n u i=build f n v i := by
  induction u generalizing n v i with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply makeSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row := fun i =>
  if i<0 then build f n ((-i).toNat/39485+1) i else false

def fill (y : Row) (i : Slot) : Row := fun j =>
  if j<0 then y j else (packet (encode i)).testBit j.toNat

theorem initial (p : Supply) (n : Nat) (i : Slot) :
    Aligned (fill (p n) i) p n i := by
  refine ⟨fun j h => ?_,fun j h => ?_⟩
  · rw [fill,if_pos h]
  simp [fill,show ¬(↑j:Int)<0 by omega]

theorem installed (f : Feed) (n : Nat) : Initial (supply f) f n := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply makeSame _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem unlimited (f : Feed) (n k : Nat) : Covers (supply f) f n k :=
  fun u _ _ => installed f u

variable {x : Row} {f : Feed} {n : Nat} {i : Slot}

theorem Aligned.returned (g : Aligned x (supply f) n i) (k : Nat) (j : Int) (l : j<0) :
    run x (23509*k) (-15976*↑k+j)=supply f (n+k) j :=
  (g.after (unlimited f n k)).base _ l

theorem Aligned.stream (g : Aligned x (supply f) n i) (k : Nat) :
    let a := Cedar.result (window x k)
    let b := orbit x k 7
    let next := f (n+k) (pair a b)
    Spruce.Window (window x k) a ∧
      (marked x k ↔ a=true) ∧ Cedar.result (window x (k+1))=older next ∧
      orbit x (k+1) 7=newer next := by
  dsimp only
  have c := g.command (unlimited f n (k+1))
  rw [c.2.2.1,(g.stored (unlimited f n k)).2,pair.restore]
  exact ⟨c.1,c.2.2.2,(g.command (unlimited f n (k+2))).2.2.1,
    (g.stored (unlimited f n (k+1))).2⟩

end Rule30.HiddenTile.Twig
