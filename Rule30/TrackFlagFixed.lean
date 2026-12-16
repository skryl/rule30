import Rule30.TrackFlagRoute
import Rule30.TwoCM

/-! A single fixed eight-rule interpreter. The self-clocked register,
the initial raw tape and every command of that tape all belong to one
physical orbit. Identifying the raw pickups with the eventual empty
command is an additional hypothesis, separated below. -/
namespace Rule30.TrackFlag.Fixed
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word)
open ForwardLoom.B75.Diagonal (data)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable (p : Two.CM.Table) (s : Two.CM.State) (b : Bool) (y : Word)

def raw := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
def packed := Twin.word Universal.program
  (Universal.initial (Two.CM.program p) (Two.CM.start p s))
def plant := mount b (raw p s) y

theorem literal (j : Nat) (l : j<(raw p s).length) :
    (plant p s b y).x (13243+j)=(raw p s)[j] := TrackFlag.literal 0 _ _ _ j l

def Stop := (plant p s b y).Stop Twin.Fixed.P (packed p s)
def Supply := (plant p s b y).Supply Twin.Fixed.P (packed p s)

theorem cm :
    (∃t,Stop p s b y t) ↔ Two.CM.Terminates p s := by
  rw [Stop,Mount.source]
  exact (Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem combined (dense : Bool) (start : Nat) :
    ((∃t,Stop p s b y t) ↔ Two.CM.Terminates p s) ∧
    ((∃t≥start,test count dense (plant p s b y).x t) ↔
      ∃n,run (plant p s b y).x (1048576*n+13577) 17=true) :=
  ⟨cm p s b y,detects (plant p s b y).armed _ _⟩

theorem conditional (dense : Bool) (start : Nat) {lag : Nat → Nat}
    (g : Supply p s b y lag) :
    (∃t≥start,test count dense (plant p s b y).x t) ↔ Two.CM.Terminates p s :=
  (Mount.spotted g dense start).trans (cm p s b y)

theorem changed (j : Int) :
    (plant p s false y).x j≠(plant p s true y).x j ↔ j=34 :=
  adjacent 0 _ _ _

theorem common (m : Nat) :
    run (plant p s b y).x (1048576*m) 18=decide (m%2=1) ∧
    (run (plant p s b y).x (1048576*m) 11=true ↔
      ∃n,n<m ∧ run (plant p s b y).x (1048576*n+13577) 17=true) :=
  station (plant p s b y).armed m

theorem forced (dense : Bool) (start : Nat) :
    ∃t≥start,test count dense (plant p s true y).x t :=
  (detects (plant p s true y).armed dense start).mpr ⟨0,pickup 0 true (raw p s) y⟩

theorem veto (lag : Nat → Nat) : ¬Supply p s true y lag := by
  intro h
  have low := Mount.quiet h 0 (by decide)
  have high : data (plant p s true y).x 0=true := pickup 0 true (raw p s) y
  change Schedule.grant 0 (plant p s true y).x 0=false at low
  rw [alwaysOn,high] at low
  exact Bool.false_ne_true low.symm

theorem loop (z : Nat) :
    ¬∃t,Stop Two.CM.example3 ⟨0,0,z⟩ b y t := by
  rw [cm,Two.CM.example3_result]
  omega

theorem falseAlarm (z : Nat) (dense : Bool) (start : Nat) :
    (¬∃t,Stop Two.CM.example3 ⟨0,0,z⟩ true y t) ∧
    ∃t≥start,test count dense (plant Two.CM.example3 ⟨0,0,z⟩ true y).x t :=
  ⟨loop true y z,forced _ _ _ _ _⟩

end Rule30.TrackFlag.Fixed
