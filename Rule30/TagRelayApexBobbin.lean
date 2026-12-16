import Rule30.TagRelayApexBobbinLand
import Rule30.TagRelayApexBobbinSource
import Rule30.TagRelayApexPeriod
import Rule30.TagRelayApexBeaconStream

/-! A closed branch of Bobbin's five-residue FIFO on one repeating
Apex command. A generated pair can drain or enter a four-cycle. -/
namespace Rule30.TagRelay.Apex.Bobbin
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase placed)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (State pop scan)
set_option maxHeartbeats 2000000

def spins : Nat := 10
def visit : Nat := 17552
def step : Finish := Land.finish
def program : Stream.Program := fun _ => step.command spins
def row (i : Nibble) := Stream.input program i
def position (i : Nibble) (n : Nat) := Stream.state program i n
def move (i : Nibble) := phase (Land.arrive i) spins
def Prepared (x : Row) (i : Nibble) := Ready x (Stream.tape program 0) i

def live : List Nibble := [1,0,4,8]
def labels : List Nibble := [3,11,14,6,7,5]++live
def state (i : Nibble) : State :=
  match i.val with
  | 3 => ⟨0,[4]⟩
  | 11 => ⟨0,[2,3]⟩
  | 14 => ⟨0,[3,1]⟩
  | 6 => ⟨1,[1]⟩
  | 7 => ⟨1,[3]⟩
  | 1 => ⟨0,[2,2]⟩
  | 0 => ⟨0,[2,1]⟩
  | 4 => ⟨0,[1,1]⟩
  | 8 => ⟨0,[1,2]⟩
  | _ => ⟨2,[]⟩

def identify (s : State) : Nibble :=
  (labels.find? (fun i => decide (state i=s))).getD 5

theorem chart (i : Nibble) (h : i∈labels) :
    move i∈labels ∧ state (move i)=pop (state i) ∧ identify (state i)=i ∧
    ((state i).ones=[] ↔ i=5) := by decide +revert +kernel

theorem clock (n : Nat) : Stream.clock program n=visit*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

theorem repeats (n : Nat) : Echo.Repeats program n := fun _ => rfl
theorem periodic (n : Nat) : Stream.tape program n=Stream.tape program 0 := (repeats n).tape
theorem loaded (i : Nibble) : Prepared (row i) i := placed _ _

variable {x : Row} {i : Nibble} {w : Word}

theorem ready (g : Prepared x i) (n : Nat) :
    Prepared (run x (visit*n)) (position i n) := by
  rw [←clock]
  exact (repeats n).ready g

theorem launch (g : Prepared x i) :
    Ready x (step.issue spins (Stream.tape program 0)) i := by
  have h := Stream.installed program 0
  rw [periodic (0+1)] at h
  exact ⟨g.base.trans h,g.word⟩

theorem next (i : Nibble) (n : Nat) : position i (n+1)=move (position i n) := rfl

theorem later (i : Nibble) (n m : Nat) :
    position i (n+m)=position (position i n) m := (repeats n).state_eq i m

theorem fifo (h : i∈labels) (n : Nat) :
    position i n∈labels ∧ state (position i n)=Source.pops (state i) n := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have a := chart _ ih.1
    rw [next,Source.pops,←ih.2]
    exact ⟨a.1,a.2.1⟩

theorem cycle (i : Nibble) (h : i∈live) (n : Nat) :
    position i (4*n)=i ∧ position i n∈live := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Nat.mul_succ,later,ih.1,next]
    exact ⟨(show ∀ j : Nibble,j∈live → position j 4=j by decide +kernel) _ h,
           (show ∀ j : Nibble,j∈live → move j∈live by decide +kernel) _ ih.2⟩

theorem stopped (n : Nat) : position 5 n=5 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next,ih];decide +kernel

theorem cutoff (n : Nat) : position 3 n=5 ↔ 5≤n := by
  by_cases h : 5≤n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [later,show position 3 5=5 by decide +kernel,stopped]
    simp
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem regular : Beacon.regular false program :=
  fun _ => Beacon.finish step (k:=spins) (by decide)

theorem alarm (g : Prepared x i) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*n+2109 ∧ position i n=5 := by
  rw [Beacon.stream g regular]
  simp only [clock,position]

theorem silent (g : Prepared x i) (h : i∈live) (dense : Bool) (t : Nat) :
    ¬Beacon.found false dense x t := by
  intro a
  obtain ⟨n,_,v⟩ := (alarm g dense t).mp a
  have b := (cycle i h n).2
  rw [v] at b
  exact (by decide : (5 : Nibble)∉live) b

/-- One common periodic exterior. The only input computation is
scanning high positions modulo five and looking up the initial code. -/
theorem encoding : ∃e : Encoding,∀(w : Word) (i : Nibble),i∈labels →
    scan 0 w=state i → Prepared (e.row w) i := by
  obtain ⟨e,h⟩ := (repeats 1).encoding (by decide) (fun w => identify (scan 0 w))
  refine ⟨e,fun u j a d => ?_⟩
  have g := h u
  rwa [d,(chart _ a).2.2.1] at g

theorem exhaustion (g : Prepared x i) (h : i∈labels)
    (e : scan 0 w=state i) (dense : Bool) :
    (∃t,Beacon.found false dense x t) ↔ ∃t,line source w t=[] := by
  rw [Source.halt,e]
  have a (n : Nat) : (Source.pops (state i) n).ones=[] ↔ position i n=5 := by
    rw [←(fifo h n).2]
    exact (chart _ (fifo h n).1).2.2.2
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,q⟩ := (alarm g dense t).mp p
    exact ⟨n,(a n).mpr q⟩
  rintro ⟨n,p⟩
  exact ⟨_,(alarm g dense _).mpr ⟨n,rfl,(a n).mp p⟩⟩

end Rule30.TagRelay.Apex.Bobbin
