import Rule30.CompassGrowthCounterRaceCode

/-!
A pure interval with a definite mismatch at either end. At every
comparison instruction, both physical amounts are distances from
the fixed read sites. This includes the surplus on the refund row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit)
open Center (word_bit)
open Center.Reverse (word short)

structure Span (z : Row) (p l r : Int) : Prop where
  low : z l≠bit (p+l)
  high : z r≠bit (p+r)
  wall : ∀ i,l<i → i<r → z i=bit (p+i)

def last (y t : Nat) := head y-↑(t/2)+1

variable {x y i t : Nat}

theorem protectedLeft (a : t≤change x) (l : right x+↑t+2<last y t) {j : Int} (h : j<last y t-1) :
    run (seed x y) t j=run (lower x) t j := by
  induction t generalizing j with
  | zero =>
    rw [run,run,seed]
    split
    · rfl
    rename_i b
    have a := (under x).2 0 (Nat.zero_le _) j (by unfold right change;omega)
    rw [run,run] at a
    rw [a,upper,if_pos (by unfold last at h;omega)]
  | succ t ih =>
    by_cases b : right x+↑(t+1:Nat)<j
    · rw [above _ _ _ b,(under x).2 _ a _ b,before _ _ (by unfold last at h;omega)]
    have u : last y (t+1)≤last y t := by unfold last;omega
    rw [run,run,step,step,ih (by omega) (by omega) (by omega),ih (by omega) (by omega) (by omega),
      ih (by omega) (by omega) (by omega)]

private theorem edgeBits (k : Nat) (h : k%26=0 ∨ k%26=3) (w : Fin 32)
    (l : (Queue.Flare.flight ((18+k)%26)).testBit w.val=true) :
    w.val.testBit 0=bit (Queue.Flare.phase (18+k)) ∧
      w.val.testBit 1≠bit (Queue.Flare.phase (18+k)+1) := by
  have u := Queue.Flare.modulo (18+k)
  rw [Queue.Flare.same u,Queue.Flare.same (i:=Queue.Flare.phase (18+k)+1)
    (j:=Queue.Flare.phase ((18+k)%26)+1) (by omega)]
  rcases show (18+k)%26=18 ∨ (18+k)%26=21 by omega with e|e <;> rw [e] at l ⊢
  · exact (by decide +kernel : ∀ i : Fin 32, (Queue.Flare.flight 18).testBit i.val=true →
      i.val.testBit 0=bit (Queue.Flare.phase 18) ∧
        i.val.testBit 1≠bit (Queue.Flare.phase 18+1)) w l
  exact (by decide +kernel : ∀ i : Fin 32, (Queue.Flare.flight 21).testBit i.val=true →
    i.val.testBit 0=bit (Queue.Flare.phase 21) ∧
      i.val.testBit 1≠bit (Queue.Flare.phase 21+1)) w l

theorem incomingEdge (y : Nat) (a : t%26=0 ∨ t%26=3) :
    run (upper y) t (last y t)≠run ether t (last y t) ∧
      ∀ j<last y t,run (upper y) t j=run ether t j := by
  let k := last y t-1
  have v := ((incoming y).run t).2
  rw [show Queue.Flare.center (Queue.Flare.site (11*y+1)) (18+t)=k by
    unfold Queue.Flare.center Queue.Flare.site k last head;omega] at v
  have f := edgeBits t a ⟨word (run (upper y) t) k 5,short ..⟩ v
  dsimp only at f
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),Int.natCast_zero,
    Int.add_zero,Int.natCast_one] at f
  constructor
  · rw [periodic,Queue.Flare.same (j:=Queue.Flare.phase (18+t)+1)
      (by unfold Queue.Flare.phase last head;omega),show last y t=k+1 by unfold k;omega]
    exact f.2
  intro j h
  by_cases b : j=k
  · rw [b,f.1,periodic]
    apply Queue.Flare.same
    unfold k Queue.Flare.phase last head
    omega
  exact before _ _ (by unfold k last at *;omega)

theorem exposed (a : t≤change x) (b : t%26=0 ∨ t%26=3)
    (h : right x+↑t+2<last y t) :
    Span (run (seed x y) t) (12+39*↑t) (right x+↑t) (last y t) := by
  obtain ⟨l,u⟩ := incomingEdge y b
  constructor
  · rw [protectedLeft a h (by omega),←periodic]
    exact (leftFront x a).1
  · rw [above _ _ _ (by omega),←periodic]
    exact l
  intro j g f
  rw [above _ _ _ g,←periodic]
  exact u j f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
