import Rule30.BobbinLogicPayout
import Rule30.BobbinLogicMaskRise
import Rule30.ForwardLoomBobbinScaleSource

/-! A fresh count in the original cyclic tag system selects genuine
exhaustion, unbounded growth, or (under a two-residue promise) arbitrary
successor states. No intervening edit or external sampler is used. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open HiddenTile.Ivy.Fifo (line Word)
set_option Elab.async false

def program (r : Nat) (p : Digit) (z : Tape) (m n : Nat) : Word :=
  Spool.input (offer r p z m n).ones

theorem raw (r : Nat) (p : Digit) (z : Tape) (m n k : Nat) :
    Spool.tape (program r p z m n) k = turns (offer r p z m n) k :=
  Spool.launch _ _

theorem exhaustion (r : Nat) (p : Digit) (z : Tape) (m n k : Nat) :
    (∃ j, line source (program r p z m n) j = []) ↔ drains (turns (offer r p z m n) k) := by
  rw [halt,Depth.drop _ (2+k),←exact]
  exact iff_of_eq (congrArg drains (raw ..))

theorem encode (r : Nat) (p : Digit) (z : Tape) (m n : Nat) :
    program r p z m n =
      Spool.stream (front (sourcePath r p) z) ++
      (List.replicate m (Spool.stream [1])).flatten ++ Spool.stream west ++
      (List.replicate n (Spool.stream [2])).flatten ++ Spool.stream east ++
      Spool.stream (rear (exitPath r p)) ++ Fifo.load Spool.endPiece := by
  have a (d : Digit) (k : Nat) :
      Spool.stream (ticks d k) = (List.replicate k (Spool.stream [d])).flatten := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ticks,Action.rep,Spool.join,←ticks,ih,List.replicate_succ,List.flatten_cons]
  rw [program,Spool.input,Fifo.load,List.flatMap_append,←Spool.stream]
  simp only [offer,load,pair,Spool.join,a,List.append_assoc,Fifo.load]

theorem raw_cost (r : Nat) (p : Digit) (z : Tape) (m n : Nat) :
    (program r p z m n).length ≤
      30*(120*(3*r+25)^3 + 30*z.length + m+n+301) + 16 := by
  have h := budget r p z m n
  rw [program,Spool.input,Fifo.load.length,List.length_append,Spool.sizePack,
    show Spool.endPiece.length = 3 by rfl]
  omega

def steer (w : Tape) := Exact.key 4 ⟨0,w⟩
def trial (r : Nat) (w : Tape) := program r 2 (steer w)

theorem readout (r m n : Nat) (w : Tape) :
    turns (offer r 2 (steer w) m n) (6*r+50) = ⟨phase (total r m n),w⟩ := by
  have d (k : Nat) : ticks 3 k = Drift.shifts k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ticks,Action.rep,←ticks,ih,Drift.shifts,Drift.shifts,List.replicate_succ]; rfl
  rw [show 6*r+50 = 6*r+49+1 by omega,turns,transfer,turn,send.append,steer,Exact.unlock]
  change pre w (send 0 (ticks 3 _)) = _
  rw [d,Drift.moved,show ∀ x : Digit, 0+x=x by decide,pre,List.append_nil]

/-- The same five-rule run includes every intermediate pair. -/
theorem intermediate (r m n k : Nat) (w : Tape) (h : k ≤ r) :
    Spool.tape (trial r w m n) (6*k) =
      ⟨4,Action.below (front (sourcePath r 2) (steer w)) (Drift.flat (6*k)) ++
        pair (m+3*k) (n+3*k) ++ Action.below (rear (exitPath r 2)) (clock k)⟩ := by
  rw [trial,raw,stages _ _ h]

theorem verdict (r m n : Nat) (f : Digit → Bool) :
    (∃ j, line source (trial r (mask (index f)) m n) j = []) ↔
      f (phase (total r m n)) = true := by
  rw [trial,exhaustion _ _ _ _ _ (6*r+50+6),turns.add,readout]
  exact (select f _).verdict

theorem unlimited (r m n : Nat) (f : Digit → Bool)
    (e : f (phase (total r m n)) = false) (j : Nat) :
    j ≤ (Spool.tape (trial r (mask (index f)) m n) (6*r+50+6+3*j)).ones.length := by
  rw [trial,raw,turns.add,turns.add,readout]
  have h := select f (phase (total r m n))
  rw [e] at h
  exact h.grows _

/-- When only phases one and three can occur, either successor can be
an arbitrary FIFO, including another prepared program. -/
theorem redirect (r m n : Nat) (s t : State) (b : Bool)
    (h : phase (total r m n) = Exact.phaseOf b) :
    Spool.tape (trial r (Exact.branch 1 3 s t) m n) (6*r+55) = (if b then t else s) := by
  rw [trial,raw,show 6*r+55 = 6*r+50+5 by omega,turns.add,readout,h,Exact.transition]

/-- The merged count is also a valid input for every Scale arithmetic
route, with a continuation prefix independent of both operands. -/
theorem arithmetic (r m n k : Nat) (op : Scale.Op) (z : Tape)
    (h : total r m n = Scale.denom op * k) :
    Spool.tape (program r 3 (Drift.command 4 (Scale.route op) z) m n)
      (6*r+49+(Scale.route op).length) = Scale.start z (Scale.factor op * k) := by
  rw [raw,turns.add,transfer,h]
  exact Drift.compute _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
