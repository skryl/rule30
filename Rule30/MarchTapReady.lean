import Rule30.MarchTapFrame

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-! Every diagnostic assignment sequence still executes a valid
physical program with the original western field. -/
open Toggle (boot)

def states (a b : Bool) (p : Plan) (h : Tape) : Nat → Bool × Bool
  | 0 => (a,b)
  | k+1 =>
    let w := states a b p h k
    (!((p k).op w.1 w.2),w.2 ^^ h k)

theorem ready (p : Plan) (a b : Bool) (h : Tape) (k : Nat) :
    Ready (skip p k) (drive (boot p a b) p h k) (states a b p h k).1 (states a b p h k).2 := by
  induction k with
  | zero =>
    rw [drive,show skip p 0=p by funext j;simp [skip]]
    exact Toggle.begin p a b
  | succ k ih =>
    rw [drive,states,show skip p (k+1)=Toggle.tail (skip p k)
      by funext j;simp [Toggle.tail,skip,Nat.add_assoc]]
    have u := Toggle.diagnostic ih.inPlace ih.data (h k)
    exact ⟨u.1,u.2⟩

theorem active (p : Plan) (a b : Bool) (h : Tape) (k : Nat) :
    let z := drive (boot p a b) p h k
    let c := ask z (p k) (-1)
    let y := drive (boot p a b) p h (k+1)
    c=(p k).op (Fifo.lane z 1) (Fifo.lane z 2) ∧
      Fifo.lane y 1=(!c) ∧ Fifo.lane y 2=(Fifo.lane z 2 ^^ h k) := by
  dsimp only
  have w := ready p a b h k
  have e := (ready p a b h (k+1)).read
  have f : ask (drive (boot p a b) p h k) (p k) (-1)=
      (p k).op (states a b p h k).1 (states a b p h k).2 :=
    Toggle.generated w.inPlace w.data
  rw [f,w.read.1,w.read.2,e.1,e.2,states]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.MovingReel.March.Tap
