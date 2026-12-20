import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoInput

/-!
The finite launch with only a repeated pad and a final pulse
to the east. The last visit consumes that pulse. Both tails
of the initial condition are blank.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def board (n : Nat) (v : Bool) (s : Pulse.State) := patch (Dual.train 201 (pads n v)) s
def time (k : Nat) := 156+12288*k
def site (k : Nat) : Int := 6+↑(time k)
def poll (z : Row) (k : Nat) := Rule30.run z (time k)
def Read (z : Row) (k : Nat) (s : Pulse.State) := Has (poll z k) (site k) 5 s.bits
def out (z : Row) (k : Nat) := Pulse.written (poll z k) (site k)
def value (z : Row) (k : Nat) := Pulse.read (poll z k) (site k)
def pin (z : Row) (k : Nat) := poll z k (site k+3)
def dir (z : Row) (k : Nat) := poll z k (site k+1)
def enabled (z : Row) (k : Nat) := poll z k (site k+4)

variable {z : Row} {s : Pulse.State} {n k : Nat} {v : Bool}

theorem literal (z : Row) (p x y a : Bool) :
    let u := patch z (init p x y a)
    u 6=a ∧ u 7=y ∧ u 8=x ∧
    ∀x' y' a' i,i≠6 → i≠7 → i≠8 → u i=patch z (init p x' y' a') i := by
  refine ⟨?_,?_,?_,?_⟩
  · cases p <;> cases x <;> cases y <;> cases a <;> rfl
  · cases p <;> cases x <;> cases y <;> cases a <;> rfl
  · cases p <;> cases x <;> cases y <;> cases a <;> rfl
  intro x' y' a' i g h l
  simp only [patch]
  split
  · rfl
  split
  · by_cases b : i<6
    · rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
      all_goals
        first
        | have e : ∀p x y a : Bool,(header (init p x y a)).testBit 0=false := by decide +kernel
          exact (e p x y a).trans (e p x' y' a').symm
        | have e : ∀p x y a : Bool,(header (init p x y a)).testBit 1=false := by decide +kernel
          exact (e p x y a).trans (e p x' y' a').symm
    have e : ∀p x y a x' y' a' : Bool,
        header (init p x y a) >>> 5=header (init p x' y' a') >>> 5 := by decide +kernel
    have q := congrArg (fun u : Nat=>u.testBit ((i-4).toNat-5)) (e p x y a x' y' a')
    dsimp only at q
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 5+((i-4).toNat-5)=(i-4).toNat by omega] at q
  rfl

theorem tails (n : Nat) (v : Bool) (s : Pulse.State) :
    (∀i,i<4 → board n v s i=false) ∧
    Rule30.Pulse.Blank (board n v s) (217+20*↑(pads n v)) := by
  refine ⟨fun _ h=>if_pos h,?_⟩
  intro i r
  rw [board,east _ _ _ (by omega)]
  exact Dual.empty _ _ (by unfold Dual.tap;omega)

theorem live (n : Nat) (v : Bool) (s : Pulse.State) :
    Loaded (board n v s) s n v := by
  apply ready
  rw [show charge n v=12*pads n v by unfold charge pads wait;omega]
  exact Dual.delay _ _

theorem Loaded.atVisit (h : Loaded z s n v) (l : k≤n) :
    Has (poll z k) (site k) 5 (bits (exec s k) (decide (k=n)) v) := by
  intro i r
  have g := visit h.1 h.2 l i r
  rw [←Ruler.add,frame,show 12+(144+12288*k)=time k by unfold time;omega,
    show (201:Int)-195+↑i+↑(time k)=site k+↑i by unfold site;omega] at g
  exact g

theorem Loaded.before (h : Loaded z s n v) (l : k<n) :
    Read z k (exec s k) := by
  have g := h.atVisit (Nat.le_of_lt l)
  simpa [bits,gap,decide_eq_false (by omega : k≠n),Read,Pulse.State.bits] using g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
