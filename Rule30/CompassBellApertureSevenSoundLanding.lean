import Rule30.CompassBellApertureSevenSoundWave
import Rule30.WatchHeadCanalEarlier

/-! Any Canal latch landing, at any elapsed time. The ordinary
oscillator is protected until the selected bit arrives. Its pin
is high on every ordinary pulse before the last one. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Landing
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Canal.Latch (Input origin distance)

def base (t m : Nat) := origin t (13*m)
def InputAt (x : Row) (t m : Nat) (a : Bool) := Input (run x t) (base t m) a
def count (t m : Nat) := 10*t+53+129*m
def pin (t m : Nat) := 13*count t m
def entry (t m : Nat) := t+(55+129*(t+4+13*m))

structure Strike (x : Row) (t m : Nat) : Prop where
  first : Break x (pin t m+12)
  earlier : ∀ i<pin t m,Ticks (run x i) → run x i 4=true
  ready : Request (run x (pin t m))
  reset : Canal.Locked (trial (run x (pin t m)) 4 true) 0 0

variable {x : Row} {t m : Nat} {a : Bool}

theorem times (t m : Nat) :
    pin t m=entry t m+118 ∧ pin t m+11=t+(55+129*distance t (13*m)) ∧
    pin t m%13=0 ∧ 13≤pin t m ∧ t<pin t m := by
  unfold pin count entry distance
  omega

theorem initial (h : InputAt x t m a) : Lower x 0 0 := by
  have q := farther (Canal.Latch.initial h.1) (13*m)
  rw [show Canal.site (13*m)-41*↑(13*m:Nat)=0 by unfold Canal.site;omega] at q
  exact q.phase (by omega)

theorem west (h : InputAt x t m a) (i : Nat) (u : i≤t) :
    Lower (run x i) 41 (12+i) := by
  have q := h.1
  rw [show t=i+(t-i) by omega,run_add] at q
  have z := farther (Canal.Latch.west q) (i+4+13*m)
  rw [show base (i+(t-i)) m-41*↑(t-i:Nat)-41*↑(i+4+13*m:Nat)=41 by
    unfold base origin distance Canal.site;omega] at z
  exact z.phase (by omega)

private theorem high (h : InputAt x t m a) (i : Nat) (u : i%13=0)
    (f : ∀ j,j+t<i → ¬Canal.hit (run (run x t) j) 41) : run x i 4=true := by
  have k : Lower (run x i) 41 (12+i) := by
    clear u
    induction i with
    | zero => exact west h 0 (by omega)
    | succ i ih =>
      by_cases l : i<t
      · exact west h _ l
      have q := ih (fun j g => f j (by omega))
      have e := f (i-t) (by omega)
      rw [←run_add,show t+(i-t)=i by omega] at e
      exact q.next e
  rw [show (4:Int)=41-↑(37:Nat) by omega,k.phase (u:=12) (by omega)]
  decide +kernel

theorem ongoing (h : InputAt x t m false) : Ongoing x := by
  have e := quiet (initial h) (Canal.Latch.never h)
  refine ⟨e,fun i z => high h _ ((e.cadence _).mp z) ?_⟩
  intro j _
  have r := Canal.Latch.quiet h (t+4+13*m) j
  rwa [show base t m-41*↑(t+4+13*m:Nat)=41 by unfold base origin distance Canal.site;omega] at r

theorem broken (h : InputAt x t m true) : Break x (pin t m+12) := by
  have g := Canal.Latch.first h
  obtain ⟨_,d,e,r,_⟩ := times t m
  rw [←d] at g
  exact failure (initial h) g (by omega) (by omega)

theorem strike (h : InputAt x t m true) : Strike x t m := by
  obtain ⟨z,v⟩ := Canal.Latch.report h (t+4+13*m)
  rw [show base t m-41*↑(t+4+13*m:Nat)=41 by unfold base origin distance Canal.site;omega] at z v
  rw [←run_add,←entry] at v
  obtain ⟨q,_,f,e⟩ := lastPulse (b:=0) v
  rw [←run_add,←(times t m).1] at f e
  have g := broken h
  have a := (times t m).2.2.1
  refine ⟨g,?_,⟨(g.cadence _ (by omega)).mpr a,f⟩,e⟩
  intro i l u
  have p := (g.cadence i (by omega)).mp u
  have d := (times t m).1
  by_cases w : i<entry t m
  · exact high h i p (fun j y => z.2 j (by unfold entry at w;omega))
  rw [show i=entry t m+(i-entry t m) by omega,run_add]
  exact q _ (by omega) (by omega)

theorem exact (h : InputAt x t m a) :
    (alarmBit.eventually x ↔ a=true) ∧ (Failed x ↔ a=true) ∧
    ((∃ i,Request (run x i)) ↔ a=true) := by
  cases a
  · obtain ⟨p,q⟩ := ongoing h
    exact ⟨iff_of_false p.safe.1 (by decide),iff_of_false p.safe.2 (by decide),
      iff_of_false (fun ⟨i,g⟩ => Bool.false_ne_true (g.2.symm.trans (q _ g.1))) (by decide)⟩
  have e := strike h
  exact ⟨iff_of_true ⟨_,e.first.first.1⟩ rfl,iff_of_true e.first.failed rfl,
    iff_of_true ⟨_,e.ready⟩ rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Landing
