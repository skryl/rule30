import Rule30.WatchHeadBalancesUse

/-!
A finite-window decoder. The window grows by one site on each side
per tick. Its initial bound may be any bound on the input support.
The decoder searches for both extreme ones and reads the register.
It needs neither the initial amounts nor the intervening history.
-/
namespace Rule30.HeadBalances

def seek (x : Row) (d : Int) (i : Int) : Nat → Int
  | 0 => i
  | n+1 => if x i then i else seek x d (i+d) n

def decode (x : Row) (r : Nat) :=
  observe x (seek x 1 (-r) (2*r)) (seek x (-1) r (2*r))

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

variable {x : Row} {s : Counts}

theorem Holds.decode (h : Holds x s) (r : Nat)
    (a : -(r:Int)≤s.left) (b : s.right+5≤r) :
    HeadBalances.decode x r=s := by
  have z := s.bounds
  rw [HeadBalances.decode,first h.read.1 _ _ a (by omega),
    last h.read.2.1 _ _ b (by omega),h.read.2.2]

theorem complete (h : Holds x s) (r : Nat)
    (a : -(r:Int)≤s.left) (b : s.right+5≤r) (m : Nat) :
    decode (run x (512*m)) (r+512*m)=s.iterate m := by
  have f (i : Nat) : (s.iterate i).left=s.left-512*i ∧
      (s.iterate i).right=s.right+512*i := by
    induction i with
    | zero => simp [Counts.iterate]
    | succ i ih =>
      rw [Counts.iterate,(s.iterate i).edges.1,(s.iterate i).edges.2,ih.1,ih.2]
      omega
  have u := f m
  exact (h.always m).decode _ (by omega) (by omega)

theorem start_decoded (s : Counts) (r : Nat)
    (a : -(r:Int)≤s.left+512) (b : s.right-512+5≤r) (m : Nat) :
    decode (run (initial s) (512+512*m)) (r+512+512*m)=s.iterate m := by
  rw [run_add]
  exact complete (ordinary s) _ (by omega) (by omega) _

end Rule30.HeadBalances
