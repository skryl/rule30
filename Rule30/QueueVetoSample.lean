import Rule30.QueueVetoEarly
import Rule30.WatchHeadCanalRun

/-!
Two autonomous preparations on the same periodic backgrounds differ
at just the sixth site. On the positive one, independently suppressing
the actual contact by a single diagnostic edit also gives infinite quiet.
-/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry

def active (b : Int) := lay b 11 0x27316
def idle (b : Int) := lay b 11 0x27336
def toggle (x : Row) (i : Int) : Row := fun j => if j=i then !x j else x j

theorem flip (b : Int) (p z n : Nat) :
    toggle (lay b p z) (b+1+↑n) = lay b p (z ^^^ 2^n) := by
  funext i
  rw [toggle,lay,lay]
  by_cases e : i≤b
  · simp [e,show i≠b+1+↑n by omega]
  simp only [if_neg e,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=b+1+↑n
  · simp [l,show (b+1+↑n-b-1).toNat=n by omega]
  rw [if_neg l,decide_eq_false (show n≠(i-b-1).toNat by omega)];simp

theorem initial (b : Int) : toggle (active b) (b+6)=idle b := by
  rw [active,show b+6=b+1+↑(5:Nat) by omega,flip]
  rfl

theorem off (b : Int) : Off (idle b) b :=
  Canal.silent (t:=11) (z:=0x27336) (k:=0) (by decide +kernel) b

def landing : Nat := 0x1caa661b696fe13

theorem arrival (b : Int) :
    First (active b) b 39 ∧ run (active b) 39=lay b 50 landing := by
  have v : inspect (fun _ z => z == landing) 39 11 0x27316=true := by decide +kernel
  obtain ⟨u,z,e,f⟩ := inspected v b
  have a : z=landing := beq_iff_eq.mp e
  subst z
  refine ⟨⟨?_,fun i h => (u.1 i h).2⟩,f⟩
  rw [active,f,hit,(lower b (11+39) landing).current,top]
  decide

theorem veto (b : Int) : Off (toggle (run (active b) 39) (b+1)) b := by
  rw [(arrival b).2,show b+1=b+1+↑(0:Nat) by omega,flip]
  exact Canal.silent (k:=2) (by decide +kernel) b

theorem report (b : Int) :
    Onset (alarm (active b) b) 40 ∧
    Onset (two (active b) b) 53 ∧ Onset (three (active b) b) 40 :=
  ⟨immediate (lower b 11 0x27316) (arrival b).1 (by decide),
   alarms (lower b 11 0x27316) (arrival b).1 (by decide)⟩

theorem negative (b : Int) (i : Nat) :
    ¬alarm (idle b) b i ∧ ¬two (idle b) b i ∧ ¬three (idle b) b i := by
  have g : ∀ t, ¬hit (run (idle b) t) b := by simpa using (off b) 0
  exact ⟨safe (intact (lower b 11 0x27336) (fun j _ => g j)),quiet (lower b 11 0x27336) g i⟩

end Rule30.QueueVeto.Contact
