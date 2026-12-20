import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkShift

/-!
For two families the generated western bit predicts an exact
reachability property of the eastern controller. It is computed
from the initial data well before the first return. There is no
claim of a westward message sent at the time of a later return.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
set_option maxRecDepth 4600
set_option maxHeartbeats 2900000

def flag (B : Bool) (s : Data) :=
  if B then (!s.bit && decide (s.acc=2)) else decide (s.acc=3)
def signal (x : Row) (a : Int) (B : Bool) (j : Nat) := flag B (observed x a j)
def ever (x : Row) (a : Int) (B : Bool) := ∃j,signal x a B j=true

theorem limited (s : Data) : exec s 4=s := by
  rcases s with ⟨h,d,l,g,b,r⟩
  revert h d l g b r
  decide +kernel

theorem short (s : Data) (k : Nat) : exec s (4+k)=exec s k := by
  induction k with
  | zero => exact limited _
  | succ k ih => rw [←Nat.add_assoc,exec,ih,exec]

theorem period (s : Data) (k : Nat) : exec s k=exec s (k%4) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k<4
    · rw [Nat.mod_eq_of_lt l]
    have u := short s (k-4)
    rw [show 4+(k-4)=k by omega] at u
    rw [u,ih _ (by omega),show (k-4)%4=k%4 by omega]

def active (H : Bool) (k : Nat) := decide (k%4=3) || (!H && decide (k%4=1))

theorem table : ∀B G H,∀k:Fin 4,
    flag B (exec (init B G H true true) k.val)=
      (gate B G H true true && active H k.val) := by
  decide +kernel

variable {x : Row} {a : Int} (B G H : Bool)

theorem output (h : ∀i,a≤i → x i=shift a B G H true true i) (k : Nat) :
    signal x a B k=(gate B G H true true && active H k) := by
  rw [signal,readout _ _ _ _ _ h,period]
  have e := table B G H ⟨k%4,by omega⟩
  dsimp only at e
  unfold active at e ⊢
  rwa [show (k%4)%4=k%4 by omega] at e

theorem forecast (h : ∀i,a≤i → x i=shift a B G H true true i) :
    ever x a B ↔ gate B G H true true=true := by
  constructor
  · rintro ⟨k,u⟩
    rw [output _ _ _ h] at u
    exact (Bool.and_eq_true_iff.mp u).1
  intro u
  exact ⟨3,by rw [output _ _ _ h,u];rfl⟩

theorem repeated (h : ∀i,a≤i → x i=shift a B G H true true i) (n : Nat) :
    signal x a B (2*n)=false ∧ signal x a B (4*n+3)=gate B G H true true := by
  rw [output _ _ _ h,output _ _ _ h,active,active,show (4*n+3)%4=3 by omega]
  simp [show 2*n%4≠3 by omega,show 2*n%4≠1 by omega]

theorem logical (h : ∀i,a≤i → x i=shift a B G H true true i) :
    ever x a B ↔ (B ^^ (G || H))=true := by
  rw [forecast _ _ _ h,logic]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
