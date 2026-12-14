import Rule30.ForwardBorrowFuture

/-!
The changed intermediate bit controls a whole arbitrary-width
decrement. A single pair of alternative preparations works at every
precision. All readings are at the original register addresses.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select toggle)

variable (h : Pair) (p : Script) {n i k : Nat}

theorem shift_route (s : Bool) (i k : Nat) :
    route p i s k=address ⟨s,s⟩ (Storage.shift p i) k := by
  induction k with
  | zero => cases s <;> rfl
  | succ k ih => rw [route,decision,ih];rfl

theorem shift_word (i k : Nat) :
    word (Storage.shift p i) 0 k=word p i k := by
  have q (m j : Nat) : word (Storage.shift p i) j m=word p (i+j) m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih => rw [word,word,ih,Nat.add_assoc,Storage.shift]
  exact q k 0

theorem simulated (a : i≤n) (r : Pair) :
    let s := control (address h p i) (p i) r
    lane (variant h p n i r) n i=result (seed ⟨s,s⟩ (Storage.shift p (i+1))) 0 := by
  funext k
  rw [answer h p a,shift_route,counted]
  rfl

theorem carry (a : i≤n) (b : (p i).b=false) (g : Guard p (i+1) k) (t : 0<k) (r : Pair) :
    word (lane (variant h p n i r) n i) 0 k=word p (i+1) k ↔
      (toggle (address h p i) r).b=true := by
  let q := Storage.shift p (i+1)
  let s := control (address h p i) (p i) r
  have u : Guard q 0 k := fun j _ _ => g (i+1+j) (by omega) (by omega)
  have z := no_change ⟨s,s⟩ q 0 u t
  dsimp only at z
  have v : input (seed ⟨s,s⟩ q) 0=q := funext (measured _ _ _)
  have w : address ⟨s,s⟩ q 0=s := by cases s <;> rfl
  rw [v,seen,w,show word q 0 k=word p (i+1) k from shift_word _ _ _] at z
  rw [simulated h p a,← from_high _ _ _ b]
  exact z

/-- At every positive width, changing the high cell switches the
arithmetic operation. The other intermediate bit is independent. -/
theorem exact_switch (a : i≤n) (b : (p i).b=false) (g : Guard p (i+1) k) (t : 0<k)
    (r e : Pair) :
    word (lane (variant h p n i r) n i) 0 k=word (lane (variant h p n i e) n i) 0 k ↔
      r.b=e.b := by
  constructor
  · intro w
    have q := carry h p a b g t r
    rw [w,carry h p a b g t e] at q
    cases z : address h p i <;> rw [z] at q <;> simpa [toggle] using q.symm
  intro q
  rw [simulated h p a,simulated h p a,from_high _ _ _ b,from_high _ _ _ b]
  have z : (toggle (address h p i) r).b=(toggle (address h p i) e).b := by
    cases address h p i <;> simp [toggle,q]
  rw [z]

end Rule30.Twin.Dual.Borrow
