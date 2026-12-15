import Rule30.CompassBellApertureSevenSoundLanding

/-! A single intervention at the written bit switches the first
four-cell phase failure on or off. The same packet reaches every
station on the unedited orbit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Landing
open Rotor.Front.Pair.Compass.Queue.Tower (trial identity)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Canal.Latch (Input origin distance)

def copy (x : Row) (t m : Nat) (v : Bool) := trial (run x t) (base t m+31) v
def delay (t m : Nat) := 55+129*distance t (13*m)+1
def InPhase (x : Row) (t : Nat) := ∀ i,face (run x i)=beat (t+i)
def Switched (x : Row) (t m : Nat) :=
  (∀ i<delay t m,face (run x i)=beat (t+i)) ∧
  face (run x (delay t m))=(false,false,true,false) ∧
  run x (delay t m) 0≠run x (delay t m-13) 0

variable {x : Row} {t m : Nat} {a : Bool}

theorem aligned (h : InputAt x t m a) (j : Nat) :
    InputAt (view x j) t (m+j) a := by
  rw [InputAt,live]
  have e : base t (m+j)-533*↑j=base t m := by unfold base origin distance Canal.site;omega
  constructor
  · intro i
    rw [view,show base t (m+j)-↑i-533*↑j=base t m-↑i by omega]
    exact h.1 _
  intro i u
  rw [view,show base t (m+j)+1+↑i-533*↑j=base t m+1+↑i by omega]
  exact h.2 i u

theorem signal (h : InputAt x t m a) (j : Nat) :
    if a=true then Strike (view x j) t (m+j) else Ongoing (view x j) := by
  cases a
  · exact ongoing (aligned h j)
  exact strike (aligned h j)

theorem duration (t m : Nat) : t+delay t m=pin t m+12 := by
  have := times t m
  unfold delay
  omega

private theorem low (h : Input x (base t m) a) : Lower x 0 t := by
  have q := farther h.1 (distance t (13*m))
  rw [show base t m-41*↑(distance t (13*m))=0 by unfold base origin Canal.site;omega] at q
  exact q.phase (by unfold distance;omega)

private theorem ahead (h : Input x (base t m) a) (i : Nat) (e : Quiet x i) :
    Lower (run x i) 0 (t+i) := by
  induction i with
  | zero => exact low h
  | succ i ih =>
    exact (ih (fun j z => e j (by omega))).next (fun g => e i (by omega) ((Canal.atZero _).mpr g))

theorem switch (h : Input x (base t m) true) : Switched x t m := by
  have q := Canal.fires (Canal.Latch.report h (distance t (13*m))).1
  let d := 55+129*distance t (13*m)
  have e : Quiet x d := q.2
  have g : ∀ i<delay t m,face (run x i)=beat (t+i) := by
    intro i u
    exact normal (ahead h _ (fun j z => e j (by unfold delay at u;unfold d;omega)))
  have k : face (run x (delay t m))=(false,false,true,false) :=
    disturbed (ahead h d e) q.1 (by unfold d distance;omega)
  refine ⟨g,k,?_⟩
  have a : 13≤delay t m := by unfold delay;omega
  have p := g (delay t m-13) (by omega)
  rw [←period (t+(delay t m-13)),show t+(delay t m-13)+13=t+delay t m by omega] at p
  simp only [beat,Canal.ground,Canal.field,show (t+delay t m)%13=12 by unfold delay distance;omega] at p
  have z : run x (delay t m-13) 0=true := congrArg (fun y => y.2.2.2) p
  have f : run x (delay t m) 0=false := congrArg (fun y => y.2.2.2) k
  rw [z,f];decide

theorem keep (h : Input x (base t m) false) : InPhase x t := by
  have e := Canal.absent (Canal.Latch.quiet h)
  exact fun i => normal (ahead h _ (fun j _ u => e ⟨j,u⟩))

theorem diagnostic (h : InputAt x t m a) (v : Bool) :
    if v=true then Switched (copy x t m v) t m else InPhase (copy x t m v) t := by
  cases v
  · exact keep (Canal.Latch.change h false)
  exact switch (Canal.Latch.change h true)

theorem changed (h : InputAt x t m a) (v : Bool) :
    alarmBit.eventually (copy x t m v) ↔ v=true := by
  cases v
  · have e : InPhase (copy x t m false) t := diagnostic h false
    exact iff_of_false (fun ⟨i,g⟩ => ordinary _ ((e i).symm.trans ((alarmBit_iff _).mp g))) (by decide)
  have e : Switched (copy x t m true) t m := diagnostic h true
  exact iff_of_true ⟨_,(alarmBit_iff _).mpr e.2.1⟩ rfl

theorem downstream (h : InputAt x t m a) (v : Bool) (j : Nat) :
    alarmBit.eventually (view (copy x t m v) j) ↔ v=true := by
  have q : view (copy x t m v) j=copy (view x j) t (m+j) v := by
    funext i
    simp only [copy,live,view,trial,show i-533*↑j=base t m+31 ↔ i=base t (m+j)+31 by
      unfold base origin distance Canal.site;omega]
  rw [q]
  exact changed (aligned h j) _

end Rule30.Watched.Control.Seven.Edge.Sound.Landing
