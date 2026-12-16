import Rule30.CopperGuardRailAdvice

/-!
The result covers any tail property of a finite state sequence.
Examples are recurring success, eventual permanent success, and
a first hit remembered by an absorbing flag.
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

variable {m : Nat}
abbrev Run (m : Nat) := Nat → Fin m
abbrev Next (m : Nat) := Nat → Fin m → Fin m

def Tail (a : Run m → Prop) :=
  ∀ (x y : Run m) (i j : Nat), (∀u,x (i+u)=y (j+u)) → (a x ↔ a y)

def Often (f : Fin m → Bool) (x : Run m) := ∀n,∃t,n≤t ∧ f (x t)=true

theorem transferOften {x y : Run m} {i j : Nat}
    (h : ∀u,x (i+u)=y (j+u)) (f : Fin m → Bool) (a : Often f x) : Often f y := by
  intro n
  obtain ⟨u,l,b⟩ := a (i+n)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i≤u by omega)
  exact ⟨j+k,by omega,by rwa [←h]⟩

theorem often (f : Fin m → Bool) : Tail (Often f) :=
  fun _ _ _ _ h => ⟨transferOften h f,transferOften (fun u => (h u).symm) f⟩

theorem sticky {f : Fin m → Bool} {x : Run m}
    (h : ∀t, f (x t)=true → f (x (t+1))=true) :
    Often f x ↔ ∃t,f (x t)=true := by
  constructor
  · intro z
    obtain ⟨u,_,b⟩ := z 0
    exact ⟨u,b⟩
  rintro ⟨t,b⟩ n
  refine ⟨t+n,by omega,?_⟩
  induction n with
  | zero => exact b
  | succ n ih => rw [←Nat.add_assoc];exact h _ ih

def promote (d : Next m) : Filter m := fun t x => some (d t x)
def states (d : Next m) (x : Entry m) : Run m := fun t =>
  (path (promote d) x t).getD x.init

variable (d : Next m) (x : Entry m)

theorem whole (t : Nat) :
    path (promote d) x t=some (states d x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [states,path,ih]
    split <;> rfl

theorem total : ¬Hit (promote d) x := by
  rintro ⟨t,h⟩
  rw [whole] at h
  contradiction

theorem invariant {a : Run m → Prop} (h : Tail a) :
    Invariant (promote d) (fun z => a (states d z)) := by
  rintro u v ⟨t,l,r,c⟩
  apply h _ _ t t
  intro n
  have g := GuardSuffix.join _ _ _ l r c n
  rwa [whole,whole,Option.some.injEq] at g

end Rule30.Copper.GuardRail
