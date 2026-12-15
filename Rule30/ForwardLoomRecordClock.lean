import Rule30.ForwardLoomRecordStage

/-! The unmodified right-moving part of the initial word contains
the Queue table and the complete launch rank. The west and right
tail bounds are independent of that rank. -/
namespace Rule30.ForwardLoom.Balance.Station
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (s : Station) (e : Nat)

def shift := s.ref.tap (s.address+1)-s.ray
def source : Row := fun i => s.ref.row e (i+s.shift)
def start := s.stage (s.source e)
def summit := s.ref.d-s.shift

theorem limits : s.edge≤s.ray ∧ s.ray≤s.summit := by
  constructor
  · have := s.far
    have := s.fits
    unfold edge lowerEdge border ray point Scale.pin
    omega
  unfold summit shift Clock.tap
  omega

theorem initial (i : Int) (h : s.ray≤i) :
    s.start e i=s.ref.row e (i+s.shift) :=
  (s.restored (s.source e)).2 0 (by omega) i (by unfold ray at h;omega)

theorem translated (u : Nat) (i : Int) :
    run (s.source e) u i=run (s.ref.row e) u (i+s.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : s.ray≤i) :
    frame (s.start e) u i=frame (s.ref.row e) u (i+s.shift) := by
  have b : ∀k≥s.ray,s.start e k=s.source e k := s.initial e
  rw [Ruler.same b _ _ h,frame,frame,s.translated]
  congr 1
  omega

theorem contact : run (s.start e) s.ticks s.point=s.sample e := by
  have w := s.trace e s.ticks s.ray (Int.le_refl _)
  rw [frame,show s.ray+↑s.ticks=s.point by unfold ray;omega,
    show s.ray+s.shift=s.ref.tap (s.address+1) by unfold shift;omega] at w
  rw [w,Escort.Gate.sample,Clock.add]
  rfl

variable {r : Nat} (p : s.ref.P=2^r)

def clock (p : s.ref.P=2^r) : Clock where
  x := s.start e
  d := s.summit
  P := s.ref.P
  E := e
  H := by
    intro i hi
    have h := s.limits.2
    rw [s.trace _ _ _ (by omega),s.initial _ _ (by omega)]
    exact (Focus.age s.ref e).H _ (by change s.ref.d≤_;unfold summit at hi;omega)
  B k := (s.summit-inspect s.edge (2^(r+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := s.limits
    have g := interior s.edge (2^(r+k))
    rw [p,←Nat.pow_add,show s.summit-↑(s.summit-inspect s.edge (2^(r+k))).toNat=
      inspect s.edge (2^(r+k)) by omega]
    exact (s.wall (s.source e)).changed _

theorem selected : (s.clock e p).tap (s.address+1)=s.ray := by
  apply Rightmost.unique ((s.clock e p).change (s.address+1))
  have b := (Focus.age s.ref e).change (s.address+1)
  rw [Focus.location] at b
  change Rightmost (frame (s.start e) (s.ref.P*2^(s.address+1))) (s.start e) s.ray
  constructor
  · rw [s.trace _ _ _ (by omega),s.initial _ _ (by omega),
      show s.ray+s.shift=s.ref.tap (s.address+1) by unfold shift;omega]
    exact b.1
  intro i hi
  rw [s.trace _ _ _ (by omega),s.initial _ _ (by omega)]
  exact b.2 _ (by unfold shift;omega)

theorem table (k : Nat) : (s.clock e p).table k (s.start e)=s.ref.table k s.ref.x := by
  apply Eq.trans _ (Focus.agedTable s.ref e k)
  unfold Clock.table
  congr 1
  funext i
  change frame (s.start e) (s.ref.P-1) (s.summit+1+↑i.val)=_
  have := s.limits.2
  rw [s.trace _ _ _ (by omega),show s.summit+1+↑i.val+s.shift=s.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

theorem location : (s.clock e p).tap (s.address+1)+↑s.ticks=s.point := by
  rw [s.selected e p,ray,Int.sub_add_cancel]

theorem actual :
    let c := s.clock e p
    c.x=s.start e ∧ c.tap (s.address+1)+↑s.ticks=s.point ∧
    run c.x s.ticks s.point=c.row s.age (c.tap (s.address+1)) ∧
    (∀u≤s.ticks+s.reserve,¬Scale.detector.fires (run c.x u)) := by
  refine ⟨rfl,s.location e p,?_,fun _ h => s.quiet _ h⟩
  rw [Clock.row,Ruler.frame,show (s.clock e p).P*s.age=s.ticks from rfl,s.location e p]

end Rule30.ForwardLoom.Balance.Station
