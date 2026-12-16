import Rule30.CouplerClock
import Rule30.WatchHeadCanalMeterResult

/-! Backward synchronization inside the Canal. Once a lower
half-line has the medium, all but a finite eastern portion of its
predecessor are forced, with no assumption on the eastern boundary. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Watched.Control (push)

def Field (x : Row) (b : Int) (p k : Nat) :=
  ∀ i : Nat, k≤i → x (b-↑i)=ground p i

def pair (x : Row) (b : Int) (i : Nat) := (x (b-↑i),x (b-↑i+1))

def close (p k : Nat) (u : Bool × Bool) : Nat → Bool × Bool
  | 0 => u
  | i+1 => push (ground (p+1) (k+i)) (close p k u i)

def Sync (p k d : Nat) :=
  ∀ u v : Bool, close p k (u,v) d = field p (k+d)

instance (p k d : Nat) : Decidable (Sync p k d) := by unfold Sync;infer_instance

variable {p k d : Nat} {b : Int} {x : Row}

theorem Field.advance (g : Field (step x) b (p+1) k) (i : Nat) (l : k≤i) :
    pair x b (i+1)=push (ground (p+1) i) (pair x b i) := by
  have z := g i l
  rw [←z,pair,pair,step,show b-↑(i+1)=b-↑i-1 by omega,
    show b-↑i-1+1=b-↑i by omega]
  simp [push,localRule]

theorem Field.scan (g : Field (step x) b (p+1) k) (n : Nat) :
    pair x b (k+n)=close p k (pair x b k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,g.advance _ (by omega),ih,close]

theorem Field.rewind (g : Field (step x) b (p+1) k) (h : Sync p k d) :
    Field x b p (k+d) := by
  have a (n : Nat) : pair x b (k+d+n)=field p (k+d+n) := by
    induction n with
    | zero => rw [Nat.add_zero,g.scan];exact h _ _
    | succ n ih => rw [←Nat.add_assoc,g.advance _ (by omega),ih,back]
  intro i l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  exact congrArg Prod.fst (a n)

theorem one (g : Lower (step x) b 4) : Lower x (b-41) 4 := by
  have z : Field (step x) b (3+1) 0 := fun i _ => g i
  have f := z.rewind (d:=8) (by decide +kernel)
  intro i
  rw [show b-41-↑i=b-↑(i+41:Nat) by omega,f _ (by omega),ground,skew]
  rfl

end Rule30.CyclicScan.Canal
