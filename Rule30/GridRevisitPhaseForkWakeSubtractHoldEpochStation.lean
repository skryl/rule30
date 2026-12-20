import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochSwitchLoad
import Rule30.LampStopBorrowToggleIntervene

/-!
The first zero test drives indefinitely many stationary half-adders.
One input at a time is taken from the independent western program.
The countdown and the independently generated payload travel east
while the arithmetic runs at fixed sites.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station
open LampStop.Borrow.Toggle
open LampStop.Borrow
open Dense (mark)
open Ruler (frame)
open HiddenTile.Relay (put)
open HiddenTile (Strip)
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

def prepend (f : Program) : Program
  | 0 => true
  | n+1 => f n
def target (f : Program) := stock (tape (prepend f)) 2
def row (x : Row) (j : Int) (p t : Nat) (d : Bool) (f : Program) :=
  Switch.mount x j p t d (target f)
def start (t n : Nat) := mark t+65+96*n
def bit (k : Nat) (d : Bool) := !(decide (0<k) ^^ d)

variable {x : Row} {j : Int} {p t k : Nat} {c d b : Bool} {f : Program}

theorem polarity (k : Nat) : bit k true=decide (0<k) ∧ bit k false=decide (k=0) := by
  by_cases w : k=0
  · subst k;decide
  simp [bit,w,show 0<k by omega]

theorem advance (f : Program) (s : Bool) (n : Nat) :
    Toggle.value (prepend f) s (n+1)=Toggle.value f (!s) n := by
  induction n with
  | zero => cases s <;> rfl
  | succ n ih => rw [Toggle.value,ih,prepend,Toggle.value]

def Linked (x : Row) (f : Program) (b : Bool) := Resume.At x (prepend f) (!b) 2

theorem join (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) :
    Linked (run (row x j p t d f) (mark t+17)) f (bit k d) := by
  rw [Linked,bit,Bool.not_not]
  exact Resume.enter (Switch.enter h d _) rfl

theorem Linked.matching (h : Linked x f b) (n : Nat) :
    Fits (run x (48+96*n)) (run (Toggle.board (prepend f) (!b)) (96*(n+1))) := by
  have a := Resume.compare h (2+4*n)
  rw [show 24*(2+4*n)=48+96*n by omega,show 24*2+(48+96*n)=96*(n+1) by omega] at a
  exact a

theorem Linked.state (h : Linked x f b) (n : Nat) :
    run x (48+96*n) (-19)=Toggle.value f b n ∧ run x (48+96*n) (-39)=f n ∧
    run x (48+96*(n+1)) (-8)=(Toggle.value f b n && f n) := by
  have a : Fits (Toggle.board (prepend f) (!b)) (Toggle.board (prepend f) (!b)) :=
    fun _ _=>rfl
  rw [h.matching n _ (by decide),h.matching n (-39) (by decide),
    h.matching (n+1) _ (by decide),Toggle.register a,Toggle.operand a,
    show 96*(n+1+1)=96*(n+1)+96 by omega,(Toggle.overflow a (n+1)).2.2,
    advance,prepend,Bool.not_not]
  trivial

theorem Linked.watch (h : Linked x f b) (r : Nat) :
    Watch.detector.fires (run x r) ↔
      ∃n,r=72+96*n ∧ Toggle.value f b n=true ∧ f n=true := by
  rw [Resume.watch h]
  constructor
  · rintro ⟨a,g,m⟩
    let n := (r-72)/96
    have q : (24*2+r)/96=n+1 := by unfold n;omega
    rw [q,advance,Bool.not_not] at g
    rw [q,prepend] at m
    exact ⟨n,by unfold n;omega,g,m⟩
  rintro ⟨n,rfl,u,v⟩
  rw [show (24*2+(72+96*n))/96=n+1 by omega,advance,Bool.not_not,prepend]
  exact ⟨by omega,u,v⟩

theorem raw (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) (n : Nat) :
    let y := row x j p t d f
    run y (start t n) (-19)=Toggle.value f (bit k d) n ∧ run y (start t n) (-39)=f n ∧
    run y (start t (n+1)) (-8)=(Toggle.value f (bit k d) n && f n) := by
  have a := (join h d f).state n
  rw [←run_add,←run_add,show mark t+17+(48+96*n)=start t n by unfold start;omega,
    show mark t+17+(48+96*(n+1))=start t (n+1) by unfold start;omega] at a
  exact a

theorem watch (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) (r : Nat) :
    Watch.detector.fires (run (row x j p t d f) (mark t+17+r)) ↔
      ∃n,r=72+96*n ∧ Toggle.value f (bit k d) n=true ∧ f n=true := by
  rw [run_add]
  exact (join h d f).watch r

theorem adder (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) (n : Nat) :
    let y := row x j p t d f
    let u := run y (start t n)
    let v := run y (start t (n+1))
    v (-19)=(u (-19) ^^ u (-39)) ∧ v (-8)=(u (-19) && u (-39)) ∧
      (Watch.detector.fires (run y (start t n+24)) ↔ v (-8)=true) := by
  obtain ⟨a,b,r⟩ := raw h d f n
  dsimp only
  rw [a,b,r,(raw h d f (n+1)).1,Toggle.value,
    show start t n+24=mark t+17+(72+96*n) by unfold start;omega,watch h d f]
  refine ⟨rfl,rfl,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨m,e,l⟩
    rwa [show n=m by omega]
  exact fun u => ⟨n,rfl,u⟩

theorem edit (h : Fetch.Signal x j p (t+34*(8*k)) c) (d : Bool) (f : Program) (b : Bool) :
    let y := run (row x j p t d f) (mark t+15)
    y (-10)=(!bit k d) ∧ Linked (run (put y (-10) (!b)) 2) f b := by
  have a := Switch.enter h d (target f)
  rw [show mark t+17=mark t+15+2 by omega,run_add] at a
  have e : Strip (run (run (row x j p t d f) (mark t+15)) 2) (-23) 24
      (pulse true (decide (0<k) ^^ d) 1).bits := by
    intro i l
    rw [row,a _ (by omega)]
    exact face_sites _ _ _ l
  rw [bit,Bool.not_not]
  exact ⟨Contact.bit e,Resume.enter (Contact.replace a (!b)) rfl⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Station
