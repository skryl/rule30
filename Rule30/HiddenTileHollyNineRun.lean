import Rule30.HiddenTileHollyNineReturn

/-! Every cell of the initial western program is fixed by a
finite number of commands. After any number of turns, the
packet and the whole remaining program return to their sites. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Routing.Op (LeftEq)

abbrev Feed := Nat → Op

def state (f : Feed) (n : Nat) (i : Phase) : Nat → Phase
  | 0 => i
  | k+1 => effect (f (n+k)) (state f n i k)

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => turn (f n) (build f (n+1) k)

theorem stable (f : Feed) (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤12287*↑u) (b : -j≤12287*↑v) :
    build f n u j=build f n v j := by
  induction u generalizing n v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply turnSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

def supply (f : Feed) (n : Nat) : Row := fun j =>
  if j<0 then build f n ((-j).toNat/12287+1) j else false

def Aligned (x : Row) (f : Feed) (n : Nat) (i : Phase) := Held x (supply f n) i

def orbit (x : Row) (k : Nat) := run x (period*k)

theorem initial (f : Feed) (n : Nat) (i : Phase) :
    Aligned (place (supply f n) i) f n i := placed (supply f n) i

theorem installed (f : Feed) (n : Nat) : LeftEq (supply f n) (turn (f n) (supply f (n+1))) := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply turnSame _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

variable {x : Row} {f : Feed} {n : Nat} {i : Phase}

theorem Aligned.ready (g : Aligned x f n i) : Held x (turn (f n) (supply f (n+1))) i :=
  ⟨g.base.trans (installed f n),g.word⟩

theorem Aligned.next (g : Aligned x f n i) : Aligned (run x period) f (n+1) (effect (f n) i) :=
  Nine.returned (o:=f n) (y:=supply f (n+1)) g.ready

theorem Aligned.after (g : Aligned x f n i) (k : Nat) :
    Aligned (orbit x k) f (n+k) (state f n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,state]
    exact ih.next

theorem Aligned.returned (g : Aligned x f n i) (k : Nat) (j : Int) (l : j<0) :
    run x (12287*k) j=supply f (n+k) j := (g.after k).base _ l

theorem Aligned.stored (g : Aligned x f n i) (k : Nat) (u : Phase) :
    shows (run x (12287*k)) u ↔ u=state f n i k :=
  observed (g.after k) u

end Rule30.HiddenTile.Holly.Home.Nine
