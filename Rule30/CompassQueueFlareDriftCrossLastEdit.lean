import Rule30.CompassQueueFlareDriftCrossLastPort

/-! A one-cell change at site 10 on the last generated head reverses the fixed site-2 verdict, with an exact delay of fifteen ticks on both firing branches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Scan.Switch (arrive testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)

def changed (x : Row) (k : Nat) := Copy.flip (run x (testAt k)) 10
def line (x : Row) (k : Nat) := splice (trace x 2) (trace (changed x k) 2) (testAt k)

theorem shifted (x : Row) (k : Nat) :
    changed x k=Cut.cut (run x (arrive k)) false := by
  rw [changed,Scan.Switch.separation,run_add];rfl

theorem veto (e : a≠b) (k : Nat) : Quiet (line (board k a b) k) := by
  have z : Scan.Switch.mark (signal k a b) 0 := by
    rw [Scan.Switch.mark,Scan.Switch.field,show slide (signal k a b) (286*↑(0:Nat))=
      signal k a b by funext j;simp [slide]]
    exact incoming e k
  intro t
  rw [line,splice]
  split
  · exact ((response k a b).2.1 e).1 _ (by unfold stamp testAt at *;omega)
  next h =>
    have u := Scan.Switch.shield z (t-testAt k)
    rw [trace,shifted]
    have y : Cut.cut (run (board k a b) (arrive k)) false=
        Scan.Switch.flip (signal k a b) 0 := by rfl
    rw [y,u,clock,clock]
    exact same (by unfold testAt at *;omega)

theorem trigger (a : Bool) (l : 0<k) :
    Hit (line (board k a a) k) (stamp k) := by
  have z := Cut.forcedWave (contactOf (standby l a k)) false
  rw [←shifted,show Cut.lag false=2 by decide] at z
  have c : clock (stamp k)=true ∧ clock (stamp k-1)=false := by
    rw [clock,clock,same (i:=40+39*↑(stamp k)) (j:=40+39*50) (by unfold stamp;omega),
      same (i:=40+39*↑(stamp k-1:Nat)) (j:=40+39*49) (by unfold stamp;omega)]
    decide
  refine ⟨?_,?_,c.1,by unfold stamp;omega,c.2⟩
  · intro t d
    rw [line,splice]
    split
    · exact (response k a a).2.2 rfl _
    next h =>
      rw [trace]
      have u := z.run (t-testAt k)
      by_cases b : t=stamp k-1
      · rw [show clock t=false by rw [b];exact c.2]
        exact Column.contact u (by unfold flightTime;unfold stamp testAt at *;omega)
      rw [Column.incoming u (by unfold flightTime;unfold stamp testAt at *;omega),Column.idle,clock]
      exact same (by unfold Column.offset site testAt;unfold testAt at h;omega)
  rw [line,splice,if_neg (by unfold testAt stamp;omega),trace]
  exact Column.contact (z.run _) (by unfold stamp flightTime testAt;omega)

def path (k : Nat) (a b c : Bool) (t : Nat) :=
  if c && decide (testAt k≤t) then run (changed (board k a b) k) (t-testAt k)
  else run (board k a b) t

def sensor (k : Nat) (a b c : Bool) (t : Nat) := path k a b c t 2
def value (a b c : Bool) := highBit a b ^^ c

theorem pin (l : 0<k) (a b c : Bool) : path k a b c (testAt k) 10=value a b c := by
  cases c <;> simp [path,changed,run,Copy.flip,read l,value]

theorem devices (l : 0<k) (a b c : Bool) :
    let y := sensor k a b c
    (value a b c=false → Hit y (stamp k)) ∧
    (value a b c=true → Quiet y) := by
  cases c
  · have y : sensor k a b false=trace (board k a b) 2 := by funext t;simp [sensor,path,trace]
    rw [y]
    have h := response k a b
    cases a <;> cases b <;> simp [value,highBit] <;> first
      | exact h.2.1 (by decide)
      | exact h.2.2 rfl
  have y : sensor k a b true=line (board k a b) k := by
    funext t
    by_cases e : t<testAt k
    · simp [sensor,path,line,splice,trace,e,Nat.not_le_of_lt e]
    simp [sensor,path,line,splice,trace,e,Nat.le_of_not_gt e]
  rw [y]
  cases a <;> cases b <;> simp [value,highBit] <;> first
    | exact trigger _ l
    | exact veto (by decide) k

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
