import Rule30.WatchHeadScale

/-!
The horizontal placement of the port depends on U. This puts the
comparison at a common physical origin for every input. The one-hot
mark for U also determines that fixed placement in the decoder.
-/
namespace Rule30.HeadScale
open HeadRates (State Lane Port tick size tape mark shift raw probe weight)

def start (u : Nat) := 624+2048*((u+1)/2)
def seat (s : State) (n : Nat) := start (s.a 2)+tick n

def Panel (v : Row) (s : State) (p : List Bool) (n : Nat) :=
  Port (shift v (seat s n)) (tape s.a p) (s.visit n).bits

def roof (v : Row) (r : Nat) := (HeadBalances.seek (flag v) (-1) r r).toNat

def decode (v : Row) (r : Nat) : State :=
  let z := roof v r
  let d := z-start (probe v z r 2)
  let b := raw v z
  ⟨fun i => HeadRates.round (weight d (d+2976*probe v z r i) (b.rate i)) (b.atLane i),b.s⟩

def radius (s : State) (p : List Bool) (n : Nat) := seat s n+2976*size s.a p

namespace Panel
variable {v : Row} {s : State} {p : List Bool} {n : Nat}

theorem next (h : Panel v s p n) : Panel (run v 736) s p (n+1) := by
  rw [Panel,HeadRates.State.visit,HeadRates.State.update,
    show (seat s (n+1):Int)=seat s n+736 by unfold seat tick;omega]
  exact HeadRates.advances h

theorem forever (h : Panel v s p 0) (k : Nat) : Panel (run v (tick k)) s p k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show tick (k+1)=tick k+736 by unfold tick;omega,run_add]
    exact ih.next

theorem fields (h : Panel v s p n) : raw v (seat s n)=(s.visit n).bits :=
  HeadRates.at_port h

theorem marked (h : Panel v s p n) (i : Lane) (k : Nat) :
    v (mark i k+↑(seat s n))=decide (k=s.a i) :=
  (h.high _ (by unfold mark;omega)).trans (HeadRates.marker s.a p i k)

theorem payload (h : Panel v s p n) (k : Nat) :
    v (HeadRates.spare k+↑(seat s n))=p[k]?.getD false :=
  (h.high _ (by unfold HeadRates.spare;omega)).trans (HeadRates.data s.a p k)

private theorem search {x : Row} {u : Int} (h : x u=true ∧ ∀ i>u, x i=false) (m : Nat)
    (j : Int) (a : u≤j) (b : j≤u+m) : HeadBalances.seek x (-1) j m=u := by
  induction m generalizing j with
  | zero => rw [HeadBalances.seek];omega
  | succ m ih =>
    rw [HeadBalances.seek]
    by_cases e : j=u
    · rw [e,h.1,if_pos rfl]
    rw [h.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

theorem locate (h : Panel v s p n) (r : Nat) (a : radius s p n≤r) :
    roof v r=seat s n := by
  unfold radius at a
  rw [roof,search (last h) _ _ (by omega) (by omega)]
  omega

theorem find (h : Panel v s p n) (r : Nat) (a : radius s p n≤r) (i : Lane) :
    probe v (seat s n) r i=s.a i := by
  have c := HeadRates.enough s.a p i
  have u : i.val<4 := i.isLt
  let k := (r-seat s n-(mark i 0).toNat)/2976
  have g : s.a i≤k := by unfold k mark;unfold radius at a;omega
  let f := fun j => v (mark i j+↑(seat s n))
  have seen (j : Nat) : f j=decide (j=s.a i) := h.marked i j
  have w : f (s.a i)=true := (seen _).trans (decide_eq_true rfl)
  obtain ⟨l,b,c⟩ := Odometer.first_spec f k
  change Odometer.first f k=s.a i
  by_cases e : Odometer.first f k=s.a i
  · exact e
  have z : Odometer.first f k=k := c ((seen _).trans (decide_eq_false e))
  have d : f (s.a i)=false := b _ (by omega)
  rw [w] at d
  contradiction

theorem parsed (h : Panel v s p n) (r : Nat) (a : radius s p n≤r) :
    decode v r=s.visit n := by
  rw [decode,h.locate r a,h.fields,h.find r a 2,
    show seat s n-start (s.a 2)=tick n by unfold seat;omega]
  have g (i : Lane) :
      HeadRates.round (weight (tick n) (tick n+2976*probe v (seat s n) r i)
        ((s.visit n).bits.rate i)) ((s.visit n).bits.atLane i)=(s.visit n).a i := by
    have q := (s.visit n).bits.bounds i
    rw [h.find r a,HeadRates.units _ _ _ q.1 q.2]
    exact s.decode n i
  exact congrArg (fun d => State.mk d (s.visit n).hand) (funext g)

end Panel
end Rule30.HeadScale
