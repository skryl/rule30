import Rule30.TrackPostResult

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

/-- Diagnostic change at just one launch site. -/
def flip (x : Row) (z : Int) : Row := fun i => if i=z then !x i else x i

theorem west (x : Row) (z : Int) (t : Nat) (i : Int) (f : i<z-↑t) :
    run (flip x z) t i=run x t i := by
  induction t generalizing i with
  | zero => simp only [run,flip,if_neg (show i≠z by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- Westward transmission at maximum speed can only lose sensitivity.
A single high center anywhere in the intervening path closes that rail. -/
def Open (x : Row) (z : Int) (n : Nat) :=
  ∀k : Nat,k<n → run x k (z-1-↑k)=false

theorem edgeDiff (x : Row) (z : Int) (n : Nat) :
    run (flip x z) n (z-↑n)≠run x n (z-↑n) ↔ Open x z n := by
  induction n with
  | zero => simp [run,flip,Open]
  | succ n ih =>
    have e : Open x z (n+1) ↔ run x n (z-1-↑n)=false ∧ Open x z n := by
      constructor
      · intro g;exact ⟨g _ (by omega),fun i v => g i (by omega)⟩
      rintro ⟨u,v⟩ i w
      by_cases y : i=n
      · rw [y];exact u
      exact v _ (by omega)
    rw [e,run,run,Rule30.step,Rule30.step,west _ _ _ _ (by omega),west _ _ _ _ (by omega),
      show z-↑(n+1:Nat)+1=z-↑n by omega,show z-↑(n+1:Nat)=z-1-↑n by omega,←ih]
    exact (show ∀a b c d : Bool,localRule a b c≠localRule a b d ↔
      b=false ∧ c≠d by decide) _ _ _ _

def clear (x : Row) (z : Int) (m : Nat) := run x (m/2) (z-1-↑((m+1)/2:Nat))

theorem two (x : Row) (z : Int) (d : Nat) :
    (Open x z ((d+1)/2) ∧ Open x (z-1) (d/2)) ↔
      ∀m,m<d → clear x z m=false := by
  constructor
  · rintro ⟨a,b⟩ m w
    unfold clear
    by_cases l : m%2=0
    · rw [show (m+1)/2=m/2 by omega];exact a _ (by omega)
    rw [show z-1-↑((m+1)/2:Nat)=z-1-1-↑(m/2:Nat) by omega]
    exact b _ (by omega)
  intro g
  constructor
  · intro k w
    have f := g (2*k) (by omega)
    rw [clear,show 2*k/2=k by omega,show (2*k+1)/2=k by omega] at f;exact f
  intro k w
  have f := g (2*k+1) (by omega)
  rw [clear,show (2*k+1)/2=k by omega,show z-1-↑((2*k+1+1)/2:Nat)=z-1-1-↑k by omega] at f
  exact f

end Rule30.TrackPrism
