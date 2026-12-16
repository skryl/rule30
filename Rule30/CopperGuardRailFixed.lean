import Rule30.CopperGuardRailObserver

/-!
The published Rail uses unbounded phase arithmetic and a growing
register. Replacing these by a finite detector and keeping the same
physical path would yield a terminating two-counter halting test.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin.Track.Fixed (input source)
open Rail (report)
variable {m : Nat} (d : Machine m) (r : Nat)

def Trial := ∃yes no : List (Entry m),yes.length≤m ∧ no.length≤m ∧
  ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
    Solves (probe source d r (input p z) yes no) (Halts (Two.step p) (Two.stopped p) z)

theorem compiler (h : Reads source d r) {a : Run m → Prop} (g : Tail a)
    (s : ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      a (watch source d (input p z)) ↔ Halts (Two.step p) (Two.stopped p) z) :
    Trial d r := by
  obtain ⟨u,v,i,j,f⟩ := reduces _ _ _ h g
  refine ⟨u,v,i,j,?_⟩
  intro n p z
  rw [←s p z]
  exact f _

def Stream (w : Word) := record source ((Queue.code source).row w)
def Reports (w : Word) := ∀k,∃t,k≤t ∧ report source Rail.default (Stream w) t

theorem truth {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)) :
    Reports (input p z) ↔ Halts (Two.step p) (Two.stopped p) z :=
  ⟨fun e => (Rail.fixed p z 0).mp (e 0),fun e k => (Rail.fixed p z k).mpr e⟩

theorem cofinal (h : Reads source d r) (f : Fin m → Bool)
    (s : ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      Often f (watch source d (input p z)) ↔ Reports (input p z)) :
    Trial d r :=
  compiler d r h (often f) (fun p z => (s p z).trans (truth p z))

theorem once (h : Reads source d r) (f : Fin m → Bool)
    (latch : ∀v t, f (watch source d v t)=true → f (watch source d v (t+1))=true)
    (s : ∀{n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
      (∃t,f (watch source d (input p z) t)=true) ↔ Reports (input p z)) :
    Trial d r :=
  cofinal _ _ h f (fun p z => (sticky (latch _)).trans (s p z))

end Rule30.Copper.GuardRail
