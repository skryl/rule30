import Rule30.DrainUnique
import Rule30.CompassAbacusPower
import Rule30.CompassDuoAlarm
import Rule30.ForwardJoin

/-!
The compiler consumes the source mark internally. Queue's external
sensors need only detect exhaustion. At a genuine command opening
the last singleton also has a unique power-of-eight signature.
This result does not select the correct openings on raw rows.
-/
namespace Rule30.Drain
open Plan (Target)
open CTS (next)
open Rotor.Front.Pair.Compass
open ForwardTandem (opening)

variable (p : Target) (w : Word)

def header := (Queue.data (compile p)).length
def row := (Queue.code (compile p)).row (seed p w)

theorem join : Halts next p.marked (CTS.initial p.prog w) ↔
    ForwardJoin.alarm (compile p).size (header p) (row p w) :=
  (exhaustion p w).trans (ForwardJoin.correct (compile p) (seed p w))

theorem duo : Halts next p.marked (CTS.initial p.prog w) ↔
    Duo.alarm (compile p).size (header p) (row p w) :=
  (exhaustion p w).trans (Duo.correct (compile p) (seed p w))

def clock (n : Nat) := opening n (trace p w n).tape

theorem signature (n k : Nat) : clock p w n=8^k ↔ Final p w n ∧ k=n+1 := by
  rw [clock,Abacus.signature]
  constructor
  · exact fun ⟨e,h⟩ => ⟨identify p w n e,h⟩
  rintro ⟨f,h⟩
  exact ⟨show (Machine.path (initial p w) n).tape=[true] by rw [f.final];rfl,h⟩
theorem power_halt : Halts next p.marked (CTS.initial p.prog w) ↔
    ∃ n k, clock p w n=8^k := by
  constructor
  · intro h
    obtain ⟨n,_,f⟩ := terminal p w h
    exact ⟨n,n+1,(signature p w ..).mpr ⟨f,rfl⟩⟩
  rintro ⟨n,k,h⟩
  exact (singleton p w).mpr ⟨n,((Abacus.signature ..).mp h).1⟩

theorem coincide (n k : Nat) (h : clock p w n=8^k) :
    (machine p).period ∣ k ∧
    clock p w n=Queue.launch (3*(n+1)) (trace p w (n+1)).tape := by
  obtain ⟨f,rfl⟩ := (signature p w n k).mp h
  refine ⟨normalized p w n f,?_⟩
  rw [h,after p w n f (n+1) (by omega)]
  change _=Queue.launch _ []
  rw [Queue.vacant,Nat.pow_mul]

end Rule30.Drain
