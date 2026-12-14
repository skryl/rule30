import Rule30.TransitDriftStrobe
import Rule30.CookQueue

/-!
A freely translated finite movie can sample any combination of spatial
and temporal offsets, including a moving glider over a finite lifetime.
Even an arbitrary predicate of a full right half-line for a finite
number of ticks has the same existence verdict on every input.
-/
namespace Rule30.Transit.Drift.Movie
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open Cook (Returns)

def strip (n : Nat) (x : Row) (t : Nat) (i : Int) :=
  fun u : Fin n => fun j : Nat => run x (t+u.val) (i+j)

def appears {n : Nat} (A : (Fin n → Nat → Bool) → Prop) (x : Row) :=
  ∃ t i, A (strip n x t i)

theorem later {x : Row} {n a b : Nat} {A : (Fin n → Nat → Bool) → Prop}
    (r : Returns x 0) (f : appears A (frame x a)) : appears A (frame x b) := by
  obtain ⟨t,i,g⟩ := f
  obtain ⟨p,h,v⟩ := r (i-t-n)
  have loop (s m : Nat) (j : Int) (e : i-t-n≤j) :
      frame x (s+p*m) j=frame x s j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,v _ (by omega) _ e,ih]
  have bound : b≤p*b := Nat.le_mul_of_pos_left b h
  let d := a+t+p*b-b
  refine ⟨d,i+↑d-t,?_⟩
  have same : strip n (frame x b) d (i+↑d-t)=strip n (frame x a) t i := by
    funext u j
    let k := i+j-↑(t+u.val:Nat)
    have z := loop (a+(t+u.val)) b k (by have := u.isLt;unfold k;omega)
    rw [show a+(t+u.val)+p*b=b+(d+u.val) by unfold d;omega,
      Ruler.add x b,Ruler.add x a,frame,frame] at z
    rw [show k+↑(d+u.val:Nat)=i+↑d-t+j by unfold k;omega,
      show k+↑(t+u.val:Nat)=i+j by unfold k;omega] at z
    exact z
  rwa [same]

theorem shared {x : Row} (r : Returns x 0) (a b : Nat) {n : Nat}
    (A : (Fin n → Nat → Bool) → Prop) :
    appears A (frame x a) ↔ appears A (frame x b) :=
  ⟨later r,later r⟩

theorem queue (p : CTS.Program) (u v : Word) {n : Nat}
    (A : (Fin n → Nat → Bool) → Prop) :
    appears A ((Queue.code p).row u) ↔ appears A ((Queue.code p).row v) := by
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  have h : ∀ j>Queue.stop p, (Queue.panel p).e.seed j=false := HeadSplit.above _ _
  exact shared (Cook.blank _ _ h) _ _ A

theorem ring (u v : Word) {n : Nat} (A : (Fin n → Nat → Bool) → Prop) :
    appears A (Ring.code.row u) ↔ appears A (Ring.code.row v) := by
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live]
  exact shared Cook.pilotReturns _ _ A

end Rule30.Transit.Drift.Movie
