import Rule30.TwoSixValveNativeRun

/-!
Remove the first command decoder from the DECY loop. The mode
comes directly from one physical cell three ticks after load.
The passes, arithmetic writes and all subsequent checkpoints
are exactly those of the ordinary moving-probe machine.
-/
namespace Rule30.Two.Six.Valve.Native
open Ray.Field (Board)
open Track (Machine)

/-- A branch without digit-address lookup, Boolean mask or header search. -/
def action (r : Row) (t : Nat) : Ray.Label 0 × Mode :=
  (0,if choice r t then .third else .stay)

def Dispatch (s : Board) (u v : Machine 0) :=
  let q := action s.row u.port.now
  ∃ b r, Track.Pass s u.port (Grid.block program q.1) b ∧
    Track.Flow s (Ray.ROM.length 0) q.2 b 0 u.first u.digits r ∧
    v=⟨r,q.1,u.first+u.digits+3,u.digits+1⟩

variable {x y n : Nat} {u v : Machine 0}

private theorem good (x y : Nat) : Ray.Field.Calibrated (board x y) :=
  Loader.calibrated _

private theorem head (x y : Nat) : Head (board x y) := Loader.headed _

theorem mode (r : Track.Reach (board x y) program (state x y) 0 u) :
    action (board x y).row u.port.now =
      (0,if 0<y then .third else .stay) := by
  have g := (actual r).active
  rw [source,Loader.physical] at g
  unfold action
  change choice (board x y).row u.port.now=_ at g
  simp only [g,decide_eq_true_eq]

theorem direct (r : Track.Reach (board x y) program (state x y) 0 u)
    {z : Track.Line} (l : Track.Listen (board x y) u.port z) :
    Track.branch (board x y) u.port z program u.pc u.first=
      action (board x y).row u.port.now := by
  have e : Track.Encodes (board x y) u (Finite.initial (state x y)) :=
    Track.represented (good _ _) (head _ _) r
  rw [e.command _ l,mode r]
  change select (0 : Ray.Label 0) (data (input x y) 0) (.decY 0 0)=_
  simp only [select,initial,(Six.first x y).2,show y≠0 ↔ 0<y by omega]
  split <;> rfl

theorem dispatch (r : Track.Reach (board x y) program (state x y) 0 u) :
    Dispatch (board x y) u v ↔ Track.Dispatch (board x y) program u v := by
  constructor
  · intro h
    obtain ⟨w,k,_⟩ := (Track.represented (good _ _) (head _ _) r).record
    obtain ⟨z,l⟩ := k.known
    refine ⟨z,l,?_⟩
    rw [direct r l]
    exact h
  rintro ⟨z,l,h⟩
  rw [direct r l] at h
  exact h

theorem advance (r : Track.Reach (board x y) program (state x y) 0 u) :
    ∃ v, Dispatch (board x y) u v ∧ Track.Reach (board x y) program (state x y) 1 v ∧
      Track.Encodes (board x y) v (Finite.step program (Finite.initial (state x y))) := by
  have e : Track.Encodes (board x y) u (Finite.initial (state x y)) :=
    Track.represented (good _ _) (head _ _) r
  obtain ⟨v,d,f,_⟩ := e.step (head x y) program
  exact ⟨v,(dispatch r).mpr d,.more r d,f⟩

/-- A run after the substituted first command. -/
inductive Run (s : Board) (x y : Nat) : Nat → Machine 0 → Prop where
  | start {u v : Machine 0} :
      Track.Reach s program (state x y) 0 u → Dispatch s u v → Run s x y 0 v
  | next {n : Nat} {u v : Machine 0} :
      Run s x y n u → Track.Dispatch s program u v → Run s x y (n+1) v

theorem equivalent :
    Run (board x y) x y n v ↔ Track.Reach (board x y) program (state x y) (n+1) v := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h
      cases h with
      | start g e => exact .more g ((dispatch g).mp e)
    intro h
    cases h with
    | more g e => exact .start g ((dispatch g).mpr e)
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | next g e => exact .more (ih.mp g) e
    intro h
    cases h with
    | more g e => exact .next (ih.mpr g) e

end Rule30.Two.Six.Valve.Native
