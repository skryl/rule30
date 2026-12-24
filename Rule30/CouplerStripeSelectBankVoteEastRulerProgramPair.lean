import Rule30.CouplerStripeSelectBankVoteEastRulerProgramLaunch
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramRanks

/-! Every chain first acts on the whole program and
then crosses every western marker coordinate. A higher marker
is a later handoff on this very same physical path. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def indexOf (n : Nat) (r : Point) := (start n-Bridge.marker r).toNat

def data (x : Row) (n s : Nat) (q : Nat → Point) (m i : Nat) :=
  answer x n (s*m) (indexOf n (q i))

def times (x : Row) (n s : Nat) (q : Nat → Point) (m i : Nat) :=
  control x n (s*m) (indexOf n (q i))

variable {x : Row} {n s i k : Nat} {q : Nat → Point}

theorem near (a : Ranks x s q) (v : Layout x n) (i : Nat) :
    Flow.site (start n) (indexOf n (q i))=Bridge.marker (q i) ∧ n+45+i<indexOf n (q i) := by
  have := a.deep v.seed i
  unfold Flow.site indexOf start
  omega

theorem ordered (a : Ranks x s q) (v : Layout x n) (e : i<k) :
    indexOf n (q i)<indexOf n (q k) := by
  have b := a.far v.seed e
  rw [←(near a v i).1,←(near a v k).1] at b
  unfold Flow.site at b
  omega

theorem programFirst (a : Ranks x s q) (v : Layout x n) (m i : Nat) :
    date x n (s*m) (n+2)<date x n (s*m) (indexOf n (q i)) := by
  have g := (near a v i).2
  suffices e : ∀t : Nat,n+2<t → date x n (s*m) (n+2)<date x n (s*m) t from e _ (by omega)
  intro t l
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : n+2=t
    · rw [←e]
      exact Flow.increasing ..
    exact Nat.lt_trans (ih (by omega)) (Flow.increasing ..)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
