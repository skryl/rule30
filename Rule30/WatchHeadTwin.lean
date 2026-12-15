import Rule30.WatchHeadSieveAppends
import Rule30.CompassQueueFastRaw

/-! Two independently variable source bits. The first two phases
both append 1, the third phase has an empty marked instruction,
then come 0 and 1. The first two commands on a two-bit input pop
both original symbols. Every mark then concerns generated data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def prog : CTS.Program :=
  ⟨5,by decide,fun i => if i.val=2 then [] else [decide (i.val≠3)]⟩

def goal : Plan.Target where
  prog := prog
  mark := ⟨2,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;change (if i.val=2 then [] else [_]).length≤2;split <;> simp

abbrev Key := Bool × Bool

def input (p : Key) := [p.1,p.2]
def yes (p : Key) := p.1 || p.2
def firstStep (p : Key) := if p.1 then 385 else 3
def endStep : Key → Nat
  | (false,false) => 27
  | (false,true) => 395
  | (true,false) => 409
  | (true,true) => 3465

def source (p : Key) := CTS.initial prog (input p)

theorem clean (p : Key) : ¬goal.marked (source p) ∧ ¬goal.marked (CTS.next (source p)) := by
  refine ⟨fun h => (by decide : (0:Nat)≠2) (congrArg Fin.val h.1),?_⟩
  rintro h
  rcases p with ⟨a,b⟩
  cases a <;> exact (by decide : (1:Nat)≠2) (congrArg Fin.val h.1)

theorem produced (p : Key) :
    (CTS.next (CTS.next (source p))).tape=(input p).filter id ∧
    (goal.marked (CTS.next (CTS.next (source p))) ↔ yes p=true) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> refine ⟨rfl,?_⟩
  · exact iff_of_false (fun h => (by decide : none≠some true) h.2) (by decide)
  all_goals exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

def upper (p : Key) := Ray.walk (55<<<17) (1+4*launch 0 (input p))
def load (p : Key) := 0x2499a+2^19*upper p
def start (p : Key) := installed (load p)

theorem charged (p : Key) : valid (load p) := by
  have h : load p%16=10 := by unfold load;omega
  simp [valid,h]

theorem top (p : Key) : Fast.Top (start p) 48 (upper p) := by
  intro i
  rw [start,show (48:Int)+↑i=29+↑(19+i:Nat) by omega,loaded,load,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x2499a<2^19),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem wall (p : Key) : Tail (start p) 0 := by
  intro i
  rw [start,installed,Int.zero_sub,Watched.Control.left]

def clock (p : Key) : Fast.Clock where
  x := start p
  d := 65
  P := 4
  E := launch 0 (input p)
  B := fun j => witness 0 65 (2^(j+2))
  H := Fast.Top.returns (k:=17) (top _) (by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (wall _).changed 65 _

theorem loaded (p : Key) : (clock p).Loaded prog := by
  rw [Fast.Clock.Loaded,show Fast.raw prog=Queue.data FirstMark.prog by
    rw [FirstMark.commands];decide +kernel]
  apply (clock p).calibration (p:=FirstMark.prog) (k:=17) (top p) rfl
  rw [FirstMark.commands]
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem observed (p : Key) :
    Halts CTS.next goal.marked (source p) ↔
      ∃ m, (clock p).RawReport (Fast.shape prog) 2 m 0 :=
  (clock p).rawObserver (p:=goal) (loaded p) rfl

theorem tap (p : Key) : (clock p).tap 7=48 := by
  apply (clock p).locate (top p) 7
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
