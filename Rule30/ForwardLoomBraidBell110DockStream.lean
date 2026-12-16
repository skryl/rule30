import Rule30.ForwardLoomBraidBell110DockDeck

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

def seed (f : Feed) (s : Phase) (east : Row) : Row := fun j =>
  if j<0 then supply f 0 j else if j<8 then (stored s.data).testBit j.toNat else east j
def state (f : Feed) (s : Phase) : Nat → Phase
  | 0 => s
  | k+1 => f k (lap (state f s k))
def Struck (x : Row) (k : Nat) := Bell110.marker x (period*k+17) (-6)
def Aligned (x : Row) (f : Feed) (n : Nat) (s : Phase) :=
  LeftEq x (supply f n) ∧ Ready x s

variable {x : Row} {f : Feed} {n : Nat} {s : Phase}

theorem initial (f : Feed) (s : Phase) (east : Row) : Aligned (seed f s east) f 0 s := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i h
  simp [seed,show ¬((i:Int)<0) by omega,show (i:Int)<8 by omega]

theorem Aligned.ready (g : Aligned x f n s) :
    LeftEq x (turn (f n) (supply f (n+1))) := g.1.trans (installed f n)

theorem Aligned.step (g : Aligned x f n s) :
    Aligned (run x period) f (n+1) (f n (lap s)) :=
  returned (y:=supply f (n+1)) (f:=f n) g.ready g.2

theorem Aligned.after (g : Aligned x f 0 s) (k : Nat) :
    Aligned (run x (period*k)) f k (state f s k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,state]
    exact ih.step

theorem Aligned.struck (g : Aligned x f 0 s) (k : Nat) :
    Struck x k ↔ state f s k=.high := by
  have a := g.after k
  have z := Bell110.localIff (y:=carry (f k) (supply f (k+1))) a.ready a.2 ⟨17,by decide⟩
  change Bell110.marker (run x (period*k)) 17 (-6) ↔ (17:Nat)=17 ∧ state f s k=.high at z
  simp only [eq_self_iff_true,true_and] at z
  rw [←z]
  unfold Struck Bell110.marker
  apply forall_congr'
  intro i
  rw [←run_add,Nat.add_assoc]

theorem runAll (f : Feed) (s : Phase) (east : Row) (k : Nat) :
    let x := seed f s east
    let r := run x (period*k)
    (LeftEq r (supply f k) ∧ Ready r (state f s k)) ∧
    (Struck x k ↔ state f s k=.high) :=
  ⟨(initial _ _ _).after k,(initial _ _ _).struck k⟩

end Rule30.ForwardLoom.Braid.Bell110Dock
