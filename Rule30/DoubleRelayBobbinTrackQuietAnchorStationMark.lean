import Rule30.DoubleRelayBobbinTrackQuietAnchorStation

/-! The capture time is always odd. A half-period shift carries
the complement of the X report to the reader, whose odd-time
polarity restores the original bit at the stationary alarm. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Watched (alarm)
open Watched.Control.Motion.Vault.Ray (Report reply extra readout letter extract)
open Rotor.Front.Pair.Compass.Queue.Station
set_option Elab.async false

def horizon (p : CTS.Program) (w : Word) (j : Nat) := arrival p w (2*j)
def atTick (p : CTS.Program) (w : Word) (j r : Nat) :=
  date p w.length (board w) j r + 2^(horizon p w j+2)

def put (p : CTS.Program) (w : Word) (j r : Nat) :=
  install w (horizon p w j) (atTick p w j r)

variable (p : CTS.Program) (w : Word) (j r : Nat)
local notation "K" => horizon p w j
local notation "T" => atTick p w j r
local notation "B" => pulse p w.length (board w) j r

theorem odd : T%2=1 := by
  have a : age 0 w+T = 2^(K+1)*(shift K+number (line p w K)+4*r+2) := by
    rw [atTick,←Nat.add_assoc,date]
    change age 0 w+time K (hands p w.length (board w) K) r+_=_
    rw [address (aligned p w K),Nat.pow_succ 2 (K+1),←Nat.mul_add]
  rw [Nat.pow_succ',age,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] at a
  omega

theorem antipode (k t : Nat) : ray (board w) (k+1) (t+2^(k+2))= !ray (board w) (k+1) t := by
  have eq (m : Nat) : ray (board w) (k+1) m=
      clock.row (age 0 w+m) (clock.tap (k+2)) := by
    rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
    rfl
  rw [eq,eq,←Nat.add_assoc]
  exact Bool.eq_not_of_ne (clock.front _ _).1

theorem marker : run (put p w j r) T (start T+↑T)= !B := by
  rw [put,contact,atTick,antipode]
  rfl

theorem response {n : Nat} (a : n%2=1) (x : Nat) :
    reply n false x= !(run (armed n x) n (start n+↑n)) := by
  rw [show start n+↑n=start n+↑(0:Nat)+↑n by omega,cut]
  simp [reply,extra,readout,extract,letter,a]

theorem report : Report (put p w j r) (due T) B := by
  have a := guarded T (data w K)
  rw [response (odd p w j r)] at a
  have e : run (armed T (data w K)) T (start T+↑T)= !B := marker p w j r
  rw [e,Bool.not_not] at a
  exact a

theorem sees : Watched.alarm.eventually (put p w j r) ↔ B=true := by
  have a := report p w j r
  cases b : B <;> rw [b] at a
  · exact ⟨fun e => (a e).elim,fun e => (Bool.false_ne_true e).elim⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,a.1⟩⟩

private theorem later {n : Nat} (a : n%2=1) (x : Nat) :
    Watched.alarm.eventually (run (armed n x) n) ↔ run (armed n x) n (start n+↑n)=false := by
  have b := guarded n x
  rw [response a] at b
  cases e : run (armed n x) n (start n+↑n) <;> rw [e] at b
  · refine ⟨fun _ => rfl,fun _ => ⟨due n-n,?_⟩⟩
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (Rotor.Front.Pair.Compass.Queue.Station.late n))]
    exact b.1
  constructor
  · rintro ⟨t,g⟩
    exact False.elim (b ⟨n+t,by rwa [run_add]⟩)
  intro z
  contradiction

def edited : Row :=
  fun i => if i=start T+↑T then !run (put p w j r) T i else run (put p w j r) T i

theorem causal : Watched.alarm.eventually (edited p w j r) ↔ ¬Watched.alarm.eventually (put p w j r) := by
  have d : edited p w j r=run (armed T (data w K ^^^ 1)) T :=
    funext (fun i => (change T (data w K) i).symm)
  rw [d,later (odd p w j r),change,if_pos rfl,sees]
  have a : run (armed T (data w K)) T (start T+↑T)= !B := marker p w j r
  rw [a,Bool.not_not]
  simp

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
