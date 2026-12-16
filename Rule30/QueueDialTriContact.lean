import Rule30.QueueDialTri
import Rule30.QueueDialTriFilm

/-!
Compact sender. The 81 eastern cells include the whole repeating
program header. We check all eight finite evolutions exactly and
use the Canal packet and lock invariants for the infinite tails.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Tower.Sentry.Canal

def count := horizon+15
def d : Int := 41*↑count
def stage (v : Bits) := lay d 11 (code v)
def westCode (v : Bits) := 0xb43a3761b3+2^41*code v

variable (v : Bits)

theorem shore : Lower (stage v) d 11 := lower _ _ _

theorem installed : Fast.Top (stage v) (d+1) (code v) := Tower.Sentry.Canal.upper _ _ _

theorem crest : Fast.Top (stage v) (d+71) 0x6be := by
  have q := (installed v).higher 70
  have e : code v >>> 70=0x6be := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  rw [e,show d+1+↑(70:Nat)=d+71 by omega] at q
  exact q

theorem bits :
    (stage v (d+24),stage v (d+30),stage v (d+41))=(!v.a,!v.b,v.c) := by
  rw [show d+24=d+1+↑(23:Nat) by omega,show d+30=d+1+↑(29:Nat) by omega,
    show d+41=d+1+↑(40:Nat) by omega,installed,installed,installed]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem centered :
    stage v=lay (d-41) 12 (westCode v) := by
  have g : ∀i : Fin 41,(westCode v).testBit i.val=Tower.Sentry.Canal.ground 11 (40-i.val) := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  have e : westCode v >>> 41=code v := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  funext i
  by_cases l : i≤d-41
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d-41-↑k := ⟨(d-41-i).toNat,by omega⟩
    rw [(shore v).west,lower]
  by_cases h : i≤d
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=d-41+1+↑k := ⟨(i-d+40).toNat,by omega⟩
    rw [Tower.Sentry.Canal.upper,show d-41+1+↑k=d-↑(40-k:Nat) by omega,shore]
    exact (g ⟨k,by omega⟩).symm
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=d+1+↑k := ⟨(i-d-1).toNat,by omega⟩
  rw [installed,show d+1+↑k=d-41+1+↑(41+k:Nat) by omega,Tower.Sentry.Canal.upper,←Nat.testBit_shiftRight,e]

private def oddFront (_t z : Nat) := z.testBit 0

private theorem test : (if v.result then
      inspect oddFront 156 11 (code v) && inspect sends 285 12 (westCode v)
    else inspect sleeps 353 11 (code v))=true := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem sender (q : v.result=true) : First (stage v) d 156 := by
  have y := test v
  rw [if_pos q,Bool.and_eq_true] at y
  obtain ⟨h,z,k,e⟩ := inspected y.1 d
  refine ⟨?_,fun t g => (h.1 t g).2⟩
  rw [stage,e,hit,top,(lower _ _ _).current]
  exact ⟨by decide,k⟩

theorem packet (q : v.result=true) :
    trace (stage v) (d-41) 12 285 ∧
    Tower.Sentry.Canal.Pulse (run (stage v) 285) (d-41) := by
  rw [centered]
  have y := test v
  rw [if_pos q,Bool.and_eq_true] at y
  exact Tower.Sentry.Canal.signal y.2 _

theorem receive (q : v.result=true) (n : Nat) :
    First (stage v) (d-41*↑n) (156+129*n) := by
  cases n with
  | zero => simpa using sender v q
  | succ n =>
    rw [show d-41*↑(n+1:Nat)=d-41-41*↑n by omega,
      show 156+129*(n+1)=285+129*n by omega]
    exact (deliver (packet v q).1 (packet v q).2 n).1

theorem blocked (q : v.result=false) : Off (stage v) d := by
  have y := test v
  rw [q,if_neg (by decide)] at y
  exact Tower.Sentry.Canal.silent y _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
