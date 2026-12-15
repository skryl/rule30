import Rule30.CompassBellCrestTempoFieldCarryCarolVeto

/-! The entire Binary parser reads only rays up through the fixed header. Thus any western copy of that band agrees for all proposed tapes, phases and waits. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Ruler (frame)
open Fast (Clock)
open Canal.Chime (shape flag program)

def same (c : Clock) (v : Row) (n : Nat) := West (c.row n) v c.d
def full (c : Clock) (v : Row) (n : Nat) := West (c.row n) v (c.d+3)

variable {c : Clock} {x y : Row} {j n k : Nat} {u : Word}

theorem full.short (a : full c x n) : same c x n := West.trim a (by omega)

theorem same.parse (a : same c x n) (k : Nat) (u : Word) :
    Binary.parse c 4 x k u=true ↔ Binary.parse c 4 (c.row n) k u=true := by
  rw [Binary.parse,Binary.parse,Clock.check,Clock.check,c.band,c.band]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun l =>
    by rw [←a i l]

theorem full.table (a : full c x n) :
    Binary.table c 4 x=Binary.table c 4 (c.row n) := by
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact (a _ (by omega)).symm

theorem full.move (a : full c x n) (t : Nat) :
    Binary.Move c shape x t ↔ Binary.Move c shape (c.row n) t := by
  rw [Binary.Move,Binary.Move]
  simp only [show shape.sum=4 by rfl,a.short.parse,Binary.wait,a.table]

theorem same.reports (a : same c x n) :
    Binary.Mark c shape 0 x ↔ Binary.Mark c shape 0 (c.row n) := by
  rw [Binary.Mark,Binary.Mark]
  simp only [show shape.sum=4 by rfl,a.parse]

theorem same.read (a : same c x n) (e : c.E+n=Binary.age k u)
    (l : u.length≤Binary.capacity c 4 k) (i : Nat) (v : Word) :
    Binary.parse c 4 x i v=true ↔ k=i ∧ v=u :=
  (a.parse i v).trans (Binary.parsed c e l i v)

theorem complete (c : Clock) (h : Binary.Loaded c program) {b : Bool}
    (e : c.E=Binary.age 0 [b]) (a : full c x 0) :
    Binary.table c 4 x=flag ∧
      (∀i v,Binary.parse c 4 x i v=true ↔ 0=i ∧ v=[b]) ∧
      (Binary.Mark c shape 0 x ↔ b=true) ∧
      (∀d,Binary.Move c shape x d ↔ d=if b then 85 else 3) := by
  have p : Binary.table c 4 (c.row 0)=flag := Binary.read _ h 0
  have g := a.short.read (show c.E+0=Binary.age 0 [b] from e) (Binary.room e _)
  refine ⟨a.table.trans p,g,?_,?_⟩
  · rw [Binary.Mark,show shape.sum=4 by rfl]
    constructor
    · rintro ⟨i,v,_,q⟩
      exact (List.cons.inj ((g _ _).mp q).2).1.symm
    rintro rfl
    exact ⟨0,[],rfl,(g _ _).mpr ⟨rfl,rfl⟩⟩
  intro d
  rw [a.move]
  have v := Binary.rawMove c h (n:=0) (k:=0) (b:=b) (w:=[]) e (Binary.room e _) d
  apply v.trans
  cases b <;> rfl

end Rule30.ForwardLoom.Carol
