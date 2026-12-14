import Rule30.WatchHeadRatesVisit

/-!
The decoder observes a single finite window. Locate the leftmost
one and the boundary z between the controller and the high tape.
Locate one marker on each lane. The two distances have fixed unit
conversions because 8 times 372 is 2976 and 4 times 736 is 2944.
The parity picks between two adjacent integers.
-/
namespace Rule30.HeadRates
open HeadBalances (seek)

def boundary (v : Row) (r : Nat) := (-27-seek v 1 (-r) r).toNat

def probe (v : Row) (z r : Nat) (i : Lane) :=
  Odometer.first (fun k => v (mark i k+↑z)) ((r-z-(mark i 0).toNat)/2976)

def position (v : Row) (z r : Nat) (i : Lane) := z+2976*probe v z r i

def weight (z d c : Nat) := (92*d+(93*c-92)*z)/273792

def decode (v : Row) (r : Nat) : State :=
  let z := boundary v r
  let b := raw v z
  ⟨fun i => round (weight z (position v z r i) (b.rate i)) (b.atLane i),b.s⟩

def radius (s : State) (p : List Bool) (n : Nat) := tick n+2976*size s.a p

private theorem first {x : Row} {l : Int} (h : Center.Edge x l) (n : Nat)
    (j : Int) (a : j≤l) (b : l≤j+n) : seek x 1 j n=l := by
  induction n generalizing j with
  | zero => rw [seek];omega
  | succ n ih =>
    rw [seek]
    by_cases e : j=l
    · rw [e,h.1,if_pos rfl]
    rw [h.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

theorem units (n a c : Nat) (lo : 1≤c) (hi : c≤3) :
    weight (tick n) (tick n+2976*a) c=a+c*n/4 := by
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with e|e|e <;>
    rw [weight,tick,e] <;> omega

namespace State
variable (s : State) (p : List Bool) (n r : Nat) (h : radius s p n≤r)
include h

theorem locate : boundary (s.row p n) r=tick n := by
  have a := enough s.a p 0
  unfold radius at h
  rw [boundary,first (s.edge p n) _ _ (by omega) (by omega)]
  omega

theorem find (i : Lane) : probe (s.row p n) (tick n) r i=s.a i := by
  have a := enough s.a p i
  have u := i.isLt
  change i.val<4 at u
  let k := (r-tick n-(mark i 0).toNat)/2976
  have g : s.a i≤k := by unfold k mark;unfold radius at h;omega
  let f := fun j => s.row p n (mark i j+↑(tick n))
  have seen (j : Nat) : f j=decide (j=s.a i) := s.marks p n i j
  have w : f (s.a i)=true := (seen _).trans (decide_eq_true rfl)
  obtain ⟨l,b,c⟩ := Odometer.first_spec f k
  change Odometer.first f k=s.a i
  by_cases e : Odometer.first f k=s.a i
  · exact e
  have z : Odometer.first f k=k := c ((seen _).trans (decide_eq_false e))
  have d : f (s.a i)=false := b _ (by omega)
  rw [w] at d
  contradiction

theorem parsed : HeadRates.decode (s.row p n) r=s.visit n := by
  rw [HeadRates.decode,s.locate p n r h,s.fields]
  have a (i : Lane) :
      round (weight (tick n) (position (s.row p n) (tick n) r i)
        ((s.visit n).bits.rate i)) ((s.visit n).bits.atLane i)=(s.visit n).a i := by
    have g := (s.visit n).bits.bounds i
    rw [position,s.find p n r h,units _ _ _ g.1 g.2]
    exact s.decode n i
  exact congrArg (fun d => State.mk d (s.visit n).hand) (funext a)

end State
end Rule30.HeadRates
