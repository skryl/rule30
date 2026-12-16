import Rule30.FlareBobbinSingleBoard

/-! X opens the upper gate, produces a first pulse, and breaks the stationary clock. Y shields it forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
private def line (i : Nat) := decide (i<114)
private theorem verified : Resend.scan (fun _ => false) line 0 115 (high false)=true := by
  decide +kernel

variable (n : Nat)

theorem ready (b : Bool) : Armed (u n b) (site (n+1)) := (highRest n b).ready.armed

theorem track (l : i≤114) :
    Rest (run (u n false) (11*i)) (site (n+1)) ∧
    opened (u n false) (site (n+1)) i ∧
    run (u n false) (11*i+9) (site (n+1)+10)=decide (i<114) := by
  have q := Resend.checked (ready n false) (highTop n false) verified i (by omega)
  rw [Nat.zero_add] at q
  exact q

theorem flight :
    Port.firstDouble (u n false) (site (n+1)) 114 ∧
    Port.firstPulse (u n false) (site (n+1)) 1263 ∧
    first (u n false) (1320+26*n) := by
  have d : Port.firstDouble (u n false) (site (n+1)) 114 := by
    have p := track n (i:=114) (by decide)
    refine ⟨⟨p.2.1,p.2.2⟩,?_⟩
    intro i l h
    have w := (track n (i:=i) (by omega)).2.2.symm.trans h.2
    rw [decide_eq_true l] at w;contradiction
  have a := highRest n false
  have f := a.start d
  rw [show 11*114+9=1263 from rfl] at f
  exact ⟨d,f,(a.time _).mpr ⟨114,d,by omega⟩⟩

theorem spatial : first (x n false) (1349+26*n) := by
  have p := (flight n).2.2
  constructor
  · rw [show 1349+26*n=29+(1320+26*n) by omega,run_add]
    exact p.1
  intro i l
  by_cases g : i≤29
  · exact (socket n (initial false)).quiet g
  rw [show i=29+(i-29) by omega,run_add]
  exact p.2 _ (by omega)

theorem positive :
    Column.initialPair (x n false) (1347+26*n) ∧
    Column.Heartbeat.breaks (x n false) (1348+26*n) := by
  have h := (lowRest n false).ready.armed
  rw [Column.time h,Column.Heartbeat.first_miss h,show 1347+26*n+2=1349+26*n by omega,
    show 1348+26*n+1=1349+26*n by omega]
  exact ⟨spatial n,spatial n⟩

theorem shield : Rounds.Protected (run (u n true) 9) (n+1+1) 10 :=
  Rounds.closes (ready n true) (highTop n true) (by decide +kernel)

theorem silent : ¬rings (x n true) := by
  have z : ¬rings (u n true) := Rounds.silent (ready n true) (highTop n true)
    (by decide +kernel)
  rintro ⟨i,p⟩
  by_cases h : i≤29
  · exact (socket n (initial true)).quiet h p
  exact z ⟨i-29,by rw [u,←run_add,Nat.add_sub_of_le (by omega)];exact p⟩

theorem exactAlarm (b : Bool) : exhausts b ↔ Column.detects (x n b) := by
  rw [outcomes,Column.equivalence (lowRest n b).ready.armed]
  cases b
  · exact iff_of_true rfl ⟨_,(spatial n).1⟩
  exact iff_of_false (by decide) (silent n)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
