import Rule30.TrackFlagSelect

/-! Two ways to select a launch on the original physical clock.
The path variant takes one sample without memory. The stationary
trials keep just one Boolean before launch. Both use the same finite
parser on the moving board and the same external Visit procedure. -/
namespace Rule30.TrackFlag.Boot
open TrackBeacon (Word reads Visit pin)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Twin.Fixed (P nonempty)
open Fixed (counted packed serial)
open Ruler (frame)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000

inductive Mode where
  | path
  | scan

def setup : Mode → Nat → Bool → Word → Mount
  | .path => Mask.loaded
  | .scan => Scanner.loaded

def gate : Mode → Nat → Row → Nat → Bool
  | .path,q,x,t => run x t (Mask.site q t)
  | .scan,_,x,t => Scanner.remember x t

def Fits : Mode → Nat → Prop
  | .path,_ => True
  | .scan,q => q<524288

/-- The band width and the absolute time are checked for consistency.
This condition contains no installed input or known launch date. -/
def check (a : Mount) (v : Word) (t : Nat) :=
  ∃j,t=a.stride*j ∧ j.log2=Scanner.grade v.length ∧
    reads a.device (frame a.x t) 0 P (Weave.input v)=true

def enter (m : Mode) (a : Mount) (n t : Nat) :=
  check a (counted n) t ∧ gate m a.q a.x t=true

def follows (m : Mode) (a : Mount) (n k t : Nat) :=
  ∃l,enter m a n l ∧ ∃r Q z,Visit a.device (frame a.x l) k r Q z ∧ t=l+r

def heard (m : Mode) (a : Mount) (t : Nat) :=
  ∃n k,follows m a n k t ∧ run a.x t (a.contact k t)=false

theorem inspect (a : Mount) (v : Word) (t : Nat) :
    check a v t ↔ t=a.start P v := by
  constructor
  · rintro ⟨j,rfl,g,h⟩
    change reads a.device (a.device.row j) 0 P (Weave.input v)=true at h
    rw [Scanner.grade,Scanner.size.property,←Weave.length] at g
    exact congrArg (a.stride*·) (Scale.exactTime nonempty h g)
  rintro rfl
  refine ⟨_,rfl,Scanner.launchBit a v,?_⟩
  exact (TrackBeacon.decoded a.device 0 0 P P (Weave.input v) (Weave.input v)).mpr ⟨rfl,rfl,rfl⟩

variable {m : Mode} {q : Nat} (g : Fits m q) (b : Bool) (u n k t : Nat)

include g

theorem permit :
    let a := setup m q b (counted u)
    gate m a.q a.x (a.start P (counted n))=true ↔ n=u := by
  cases m with
  | path => exact Mask.compare q b u n
  | scan => exact Scanner.compare q g b u n

theorem admission :
    let a := setup m q b (counted u)
    enter m a n t ↔ n=u ∧ t=a.start P (counted u) := by
  intro a
  rw [enter,inspect]
  constructor
  · rintro ⟨rfl,e⟩
    have d := (permit g b u n).mp e
    exact ⟨d,by rw [d]⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,(permit g b n n).mpr rfl⟩

theorem commands :
    let a := setup m q b (counted u)
    follows m a n k t ↔ n=u ∧ a.Open P (counted u) k t := by
  intro a
  constructor
  · rintro ⟨l,e,h⟩
    obtain ⟨d,r⟩ := (admission g b u n l).mp e
    subst l
    exact ⟨d,h⟩
  rintro ⟨rfl,v⟩
  exact ⟨_,(admission g b n n _).mpr ⟨rfl,rfl⟩,v⟩

theorem signal :
    let a := setup m q b (counted u)
    heard m a t ↔ a.Stop P (counted u) t := by
  intro a
  constructor
  · rintro ⟨r,j,v,w⟩
    exact ⟨j,((commands g b u r j t).mp v).2,w⟩
  rintro ⟨j,v,w⟩
  exact ⟨u,j,(commands g b u u j t).mpr ⟨rfl,v⟩,w⟩

variable (p : Two.CM.Table) (s : Two.CM.State)

theorem cm :
    (∃t,heard m (setup m q b (packed p s)) t) ↔ Two.CM.Terminates p s := by
  refine (exists_congr (signal g b (serial p s))).trans ?_
  rw [Mount.source]
  exact (Track.Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem supplied (dense : Bool) (d : Nat) {lag : Nat → Nat}
    (h : (setup m q b (packed p s)).Supply P (packed p s) lag) :
    (∃t≥d,test count dense (setup m q b (packed p s)).x t) ↔ Two.CM.Terminates p s :=
  (Mount.spotted h dense d).trans
    ((exists_congr (signal g b (serial p s))).symm.trans (cm g b p s))

end Rule30.TrackFlag.Boot
