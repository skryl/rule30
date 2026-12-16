import Rule30.ForwardLoomBraidBell110BobbinBand

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (compiled)

def shape := [5,5,5,1,5]
def table (x : Row) (d : Nat) : Word := List.ofFn fun i : Fin 21 => x (↑d+↑i.val)
def duration (x : Row) (d k : Nat) (b : Bool) (v : Word) :=
  Binary.pop k b+2^(k+1+v.length)*2*Binary.body
    (if b then Fast.fetchRaw shape (table x d) (3*k) else [])
def Move (x : Row) (d t r : Nat) :=
  ∃ k b v,Parse x d t k (b::v) ∧ r=duration (sample x t) d k b v
def Route (x : Row) (d : Nat) : Nat → Nat → Prop
  | 0,t => t=0
  | k+1,t => ∃s r,Route x d k s ∧ Move x d s r ∧ t=s+r
def Report (x : Row) (k t : Nat) :=
  ∃d,HeaderAt x d ∧ Route x d k t ∧ Parse x d t k []

/-- One fixed external reader, supplied only the physical row. -/
def reader (x : Row) := ∃k t,Report x k t

theorem moves (n : Nat) (w : Word) (t r : Nat) :
    let c := sender n w
    Move c.x (compiled w).length t r ↔ Binary.Move c (Fast.shape source) (c.row t) r := by
  dsimp only
  rw [Move,Binary.Move]
  apply exists_congr
  intro k
  apply exists_congr
  intro b
  apply exists_congr
  intro v
  exact and_congr (parses n w t k (b::v)) Iff.rfl

theorem routes (n : Nat) (w : Word) (k t : Nat) :
    let c := sender n w
    Route c.x (compiled w).length k t ↔ Visit c k t := by
  dsimp only
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Route,Visit]
    apply exists_congr
    intro s
    apply exists_congr
    intro r
    exact and_congr (ih s) (and_congr (moves n w s r) Iff.rfl)

theorem reports (n : Nat) (w : Word) (k t : Nat) :
    Report (origin n w) k t ↔ Stop (sender n w) k t := by
  rw [Report]
  constructor
  · rintro ⟨d,h,a,b⟩
    rw [(headerAt _ _ _).mp h] at a b
    exact ⟨(routes n w _ _).mp a,(parses n w _ _ _).mp b⟩
  rintro ⟨a,b⟩
  exact ⟨_,(headerAt _ _ _).mpr rfl,(routes n w _ _).mpr a,(parses n w _ _ _).mpr b⟩

theorem exactReader (n : Nat) (w : Word) : reader (origin n w) ↔ drains w := by
  rw [reader,←external n w]
  exact exists_congr fun k => exists_congr fun t => reports n w k t

theorem firstTime (n : Nat) (w : Word) (k t : Nat) :
    Report (origin n w) k t ↔ Fifo.lag w≤k ∧ FirstEmpty w (k-Fifo.lag w) ∧
      t=Binary.elapsed source (compiled w) k := by
  rw [reports]
  by_cases g : Fifo.lag w≤k
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [firstStop,and_iff_right g,Nat.add_sub_cancel_left]
  exact iff_of_false (fun h => g (noEarly _ _ _ _ h)) (fun h => g h.1)

end Rule30.ForwardLoom.Bobbin.Port
