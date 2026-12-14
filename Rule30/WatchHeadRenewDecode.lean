import Rule30.WatchHeadRenewCounts

/-!
Find both ends in an arbitrary sufficiently large window and decode
both amounts and the next address on any visit. The rest of the
interior may host a receiver. Even without a receiver, any pair
of naturals and either initial order can run indefinitely.
-/
namespace Rule30.HeadRenew
open HeadBalances (seek Counts)
open HeadSplit (odd)

def decode (x : Row) (r : Nat) :=
  unpack x (seek x 1 (-r) (2*r)) (seek x (-1) r (2*r))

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

private theorem last {x : Row} {r : Int} (h : x r=true ∧ ∀ i>r, x i=false) (n : Nat)
    (j : Int) (a : r≤j) (b : j≤r+n) : seek x (-1) j n=r := by
  induction n generalizing j with
  | zero => rw [seek];omega
  | succ n ih =>
    rw [seek]
    by_cases e : j=r
    · rw [e,h.1,if_pos rfl]
    rw [h.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

variable {v : Row} {s : Counts}

theorem Holds.decode (h : Holds v s) (r : Nat)
    (a : -(r:Int)≤lower s) (b : upper s≤r) :
    HeadRenew.decode v r=(s.a,s.b,s.q) := by
  have z := room s
  unfold base at z
  rw [HeadRenew.decode,first h.edge _ _ a (by omega),
    last h.extreme _ _ b (by omega),h.read]

theorem complete (h : Holds v s) (r : Nat)
    (a : -(r:Int)≤lower s) (b : upper s≤r) (m : Nat) :
    let next := s.iterate m
    decode (run v (8*m)) (r+8*m)=(next.a,next.b,next.q) := by
  have u := positions s m
  exact (h.always m).decode _ (by omega) (by omega)

theorem unbounded (h : Holds v s) (r : Nat)
    (a : -(r:Int)≤lower s) (b : upper s≤r) (m : Nat) :
    decode (run v (16*m)) (r+16*m)=(s.a+m,s.b+m,s.q) := by
  have u := complete h r a b (2*m)
  dsimp only at u
  rw [show 8*(2*m)=16*m by omega,(s.together m).1,(s.together m).2.1,
    (s.together m).2.2.1] at u
  exact u

def load (s : Counts) (tail : Row) : Row := fun i =>
  if i≤lower s then decide (i=lower s)
  else if i<base s then tail i
  else (word (odd s.a) (odd s.b) s.q).testBit (i-base s).toNat

theorem prepared (s : Counts) (tail : Row) : Holds (load s tail) s := by
  have u := room s
  constructor
  · constructor
    · simp [load]
    intro i hi
    simp [load,Int.le_of_lt hi,Int.ne_of_lt hi]
  intro i
  rw [load,if_neg (by omega),if_neg (by omega),show (base s+↑i-base s).toNat=i by omega]

end Rule30.HeadRenew
