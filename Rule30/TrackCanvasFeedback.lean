import Rule30.TrackCanvasClock
import Rule30.TrackCanvasContact

/-!
The unedited 11 run generates two 01 payloads in every active Y tape.
They become the two variable letters in the next X tape. One diagnostic
changes just their two landing contacts, leaving the remaining program
untouched. All four resulting boards execute the corresponding ordinary
source continuation.
-/
namespace Rule30.TrackCanvas.Feedback
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open DoubleRelay.Bobbin
open TagRelay.Apex
open TagRelay.Apex.Beacon
open Station
open Contact (change)
set_option Elab.async false
set_option maxHeartbeats 2500000

def live := install true true true
def slot (k : Nat) := 2*(k+1)+1
def opening (k : Nat) := atVisit live (slot k)
def replaced (k : Nat) (a b : Bool) := change (opening k) a b
def resume (k : Nat) (a b : Bool) := run (replaced k a b) 101877

/-- Any change is specified in terms of structure in the generated tape.
Each argument changes one letter in a one-hot Y record. -/
def middle (a b : Bool) : CTS.Config (source true) :=
  Weave.pivot (machine true).compile true
    [some false,none,some false,some a,none,some false,none,some false,some b,none]

theorem middlePass (a b : Bool) :
    Code.pass (middle a b)=xQueue true (pending a b) := by
  rw [middle,Weave.second,stored]
  cases a <;> cases b <;> rfl

theorem middleBits (a b : Bool) :
    (middle a b).tape.length=64 ∧ (middle a b).tape[23]?=some a ∧
      (middle a b).tape[55]?=some b := by
  decide +revert +kernel

theorem cycles (k : Nat) :
    Long.state (tables true) (Bank.phase (initial true true)) (slot k)=3 := by
  rw [slot,rotateY,oneRound,loop]
  rfl

theorem genuine (k : Nat) : sample true live (slot k)=middle true true := by
  rw [sample,live,install,measured (enters _ _),cycles,queue,if_neg (by unfold slot;omega)]
  rfl

theorem prepared (k : Nat) :
    Ready (opening k) ((Bridge.compile (writeY true)).tape (stock (tables true))) 3 := by
  have h := supply (enters (tables true) (initial true true)) (slot k)
  have s : tables true (slot k)=writeY true := if_neg (by unfold slot;omega)
  have w : Stream.tape (Long.program (tables true)) (slot k+1)=stock (tables true) := by
    apply Echo.Repeats.tape
    intro n
    simp only [Long.program,tables,show (slot k+1+n)%2=n%2 by unfold slot;omega]
  rw [cycles,s,w] at h
  exact h

theorem contacts (k : Nat) :
    run live (visit (slot k)+439801) 42489=true ∧
    run live (visit (slot k)+439801) 42490=true := by
  rw [run_add]
  exact Contact.received (prepared k)

theorem altered (k : Nat) (a b : Bool) (j : Int) :
    replaced k a b j≠run live (visit (slot k)+439801) j ↔
      (j=42489 ∧ a=false) ∨ (j=42490 ∧ b=false) := by
  rw [run_add]
  exact Contact.only (prepared k) a b j

theorem ordinary (k : Nat) :
    resume k true true=atVisit live (slot k+1) := by
  have z : ∀x : Row,∀n : Nat,
      run (run (run x n) 439801) 101877=run x (n+439801+101877) := by
    intro x n
    rw [run_add x (n+439801),run_add]
  rw [resume,replaced,Contact.untouched (prepared k)]
  exact (z live (visit (slot k))).trans (congrArg (run live) (show
    visit (slot k)+439801+101877=visit (slot k+1) by unfold visit;omega))

theorem returns (k : Nat) (a b : Bool) :
    Ready (resume k a b) (stock (tables true)) (Bank.phase (pending a b)) :=
  Contact.routed (prepared k) a b

theorem nextCells (k : Nat) (a b : Bool) :
    let x := run (resume k a b) 663
    x (-518)=a ∧ x (-458)=b ∧ x (-361)=true ∧ x (-365)=false := by
  have h := returns k a b
  have g := Stream.installed (Long.program (tables true)) 0
  have r := Bank.raw (Bridge.script writeX) (v:=pending a b)
    (x:=resume k a b) (y:=Stream.tape (Long.program (tables true)) 1)
    ⟨h.base.trans g,h.word⟩
  obtain ⟨x,y,z,w,_⟩ := r
  obtain ⟨u,v,i,j⟩ := Bank.independent a b true false
  exact ⟨x.trans u,y.trans v,z.trans i,w.trans j⟩

/-- Subsequent visits recover exactly the source that consumed the
modified Y symbols. The other two letters and the cyclic phase survive. -/
theorem follows (k : Nat) (a b : Bool) (n : Nat) :
    let r := read (run (resume k a b) (541678*n+663))
    queue true n (Bank.phase r)=Code.epoch (Code.pass (middle a b)) n := by
  have q := returns k a b
  have h := Stream.resume (p:=Long.program (tables true)) q n
  rw [(Long.computed (tables true) (Bank.phase (pending a b)) n).1,
    (Long.computed (tables true) (Bank.phase (pending a b)) n).2] at h
  have r := Stream.installed (Long.program (tables true)) n
  rw [←(Bank.inverse (Long.state (tables true) (Bank.phase (pending a b)) n)).2] at h
  have z := Bank.raw (Bridge.script (tables true n))
    (v:=Bank.value (Long.state (tables true) (Bank.phase (pending a b)) n))
    (x:=run (resume k a b) (541678*n)) (y:=Stream.tape (Long.program (tables true)) (n+1))
    ⟨h.base.trans r,h.word⟩
  obtain ⟨d,e,u,v,w⟩ := z
  dsimp only
  rw [middlePass,run_add,read,d,e,u,v]
  have j : ∀w : Nibble,Bank.label (Bank.a w) (Bank.b w) (Bank.c w) (Bank.d w)=w :=
    by decide +kernel
  rw [j,(Bank.inverse _).2]
  clear q h r d e u v w
  induction n with
  | zero => rw [Long.state,queue,if_pos rfl,(Bank.inverse _).1,Code.epoch]
  | succ n ih => rw [Long.state,update,ih,Code.epoch]

theorem alarmAfter (k : Nat) (a b : Bool) (t : Nat) :
    Stamp.detector.fires (run (replaced k a b) t) ↔
      ¬(a && b)=true ∧ ∃n,2*delay true a b≤n ∧ t=101877+541678*n := by
  have h := returns k a b
  constructor
  · intro d
    have m := Stamp.dense d
    by_cases l : t+2109<101877
    · have z := (Long.frame (p:=Long.program (tables true)) h
        (fun i => Long.complete (tables true i)) 0).blank
      rw [Stream.clock,run] at z
      exact False.elim (Long.gap m l (by unfold Long.count;omega) z)
    obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le (show 101877≤t+2109 by omega)
    rw [r,Long.shift] at m
    obtain ⟨n,s,z⟩ := (Long.tables (f:=tables true) h true u).mp m
    rw [afterHandoff,Bool.true_and] at z
    exact ⟨z.1,n,z.2,by omega⟩
  rintro ⟨c,n,q,rfl⟩
  rw [run_add]
  apply (Stamp.tables (f:=tables true) h _).mpr
  exact ⟨n,rfl,(afterHandoff true a b n).mpr ⟨by rwa [Bool.true_and],q⟩⟩

end Rule30.TrackCanvas.Feedback
