import Rule30.QueueDialQuadrantStretch

/-! The stretched register still decodes an arbitrary complete tape with the same finite band width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


def matchAt (q : Clock) (x : Row) (j : Nat) (w : Word) :=
  q.check x (grow (launch j w)) (Fast.precision j w)

def advances (q : Clock) (size len : Nat) (x : Row) (d : Nat) :=
  ∃j b v,matchAt q x j (b::v)=true ∧
    let m := q.wait size len x j b v
    d=m*factor (launch j (b::v)) m

theorem exactAt (q : Clock) (z : q.E=0) (j : Nat) (w : Word) (k : Nat) (v : Word) :
    matchAt q (q.row (grow (launch j w))) k v=true ↔ k=j ∧ v=w := by
  rw [matchAt,q.test,z,Nat.zero_add]
  constructor
  · intro g
    have d := faithful _ _ _ g
    have f := Fast.position d
    subst k
    exact ⟨rfl,((Fast.comparison ..).mp d).symm⟩
  rintro ⟨rfl,rfl⟩;rfl

variable (p : CTS.Program) (w : Word) (n : Nat)

def start := grow (Bearing.openAt p w n)
def instant := 1+(meter p w).P*start p w n
def opening := (meter p w).row (start p w n)

theorem physical :
    opening p w n=frame (bed p w) (instant p w n) := by
  rw [instant,Ruler.add];rfl

theorem synchrony : instant p w n%143=1 := by
  rw [instant,Nat.add_mod,Nat.mul_mod,start,angular,Nat.mul_zero]

theorem readAt (k : Nat) (v : Word) :
    matchAt (meter p w) (opening p w n) k v=true ↔ k=3*n ∧ v=flow p w n :=
  exactAt _ rfl _ _ _ _

theorem motion (b : Bool) (v : Word) (g : flow p w n=b::v) (t : Nat) :
    advances (meter p w) p.size (data p).length (opening p w n) t ↔
      t=cost p (3*n) b v * factor (Bearing.openAt p w n) (cost p (3*n) b v) := by
  have e : Bearing.openAt p w n=launch (3*n) (b::v) := by rw [Bearing.openAt,g]
  have f := (meter p w).duration (Bearing.loaded p w) (start p w n) (3*n) b v
  change (meter p w).wait _ _ (opening p w n) _ _ _=_ at f
  constructor
  · rintro ⟨j,c,u,r,h⟩
    obtain ⟨rfl,vv⟩ := (readAt p w n ..).mp r
    rw [g] at vv
    obtain ⟨rfl,rfl⟩ := List.cons.inj vv
    rw [e,←f];exact h
  intro h
  refine ⟨3*n,b,v,(readAt p w n ..).mpr ⟨rfl,g.symm⟩,?_⟩
  rw [e,←f] at h;exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
