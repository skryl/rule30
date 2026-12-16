import Rule30.WatchHeadCanalTwinGateRailSource

/-! One detector location for every source distance. An early
signal reads 10, a late signal reads 01, and a quiet line reads 00. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Meter.Thirteen
open Two (Data)
open Line (ports)
set_option Elab.async false

def station (n k : Nat) := west n-41*↑k
def visit (k : Nat) (a : Bool) := 852+129*k+13*a.toNat
def readAt (k : Nat) (a : Bool) := visit k a+50
def index (n : Nat) := 9+13*n
def instant (n : Nat) (a : Bool) := 2063+1677*n+13*a.toNat
def level (p : Data) (a : Bool) := (ports p).2 && ((ports p).1 == a)

variable {x : Row} {p : Data} {n k : Nat}

theorem reaches (e : Row) (n k : Nat) (l : (ports p).2=true) :
    Carry (run (row p e n) (visit k (ports p).1)) (station n k) := by
  rw [show visit k (ports p).1=launch p+129*k by unfold visit launch;omega,run_add]
  exact (active e n l).2.repeat k

theorem resting (e : Row) (n k : Nat) (l : (ports p).2=false) (t : Nat) :
    Lower (run (row p e n) t) (station n k) (4+t+k) :=
  Line.reach (quiet e n l t) k

theorem heard (e : Row) (n k : Nat) (p : Data) (a : Bool) :
    run (row p e n) (readAt k a) (station n k-21)=level p a := by
  cases f : (ports p).2
  · have r := (resting e n k f (readAt k a)).phase (u:=9)
      (by unfold readAt visit;omega)
    rw [level,f]
    exact r 21
  let t := readAt k a-visit k (ports p).1
  have u : readAt k a=visit k (ports p).1+t := by
    unfold t readAt visit
    cases a <;> cases (ports p).1 <;> simp <;> omega
  have v : t=37 ∨ t=50 ∨ t=63 := by
    unfold t readAt visit
    cases a <;> cases (ports p).1 <;> simp <;> omega
  rw [u,run_add,(reaches e n k f).signal v,level,f]
  unfold t readAt visit
  cases a <;> cases (ports p).1 <;> simp <;> omega

theorem place (n : Nat) : station n (index n)=451 := by
  unfold station west index;omega

theorem fixed (p : Data) (e : Row) (n : Nat) (a : Bool) :
    run (row p e n) (instant n a) 430=level p a := by
  have g := heard e n (index n) p a
  rw [place,show readAt (index n) a=instant n a by
    unfold readAt visit index instant;omega] at g
  exact g

theorem fixedQuiet (e : Row) (n : Nat) (l : (ports p).2=false) (t : Nat) :
    Lower (run (row p e n) t) 451 t := by
  have g := resting e n (index n) l t
  rw [place] at g
  exact g.phase (by unfold index;omega)

theorem fixedActive (e : Row) (n : Nat) (l : (ports p).2=true) :
    Carry (run (row p e n) (2013+1677*n+13*(ports p).1.toNat)) 451 := by
  have g := reaches e n (index n) l
  rw [place,show visit (index n) (ports p).1=2013+1677*n+13*(ports p).1.toNat by
    unfold visit index;omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
