import Rule30.PentaTollSwiftWakeStreamOdd

/-!
Complete successive n-bit batches. The lag is the smallest integer
at least n congruent to one modulo four. It depends only on width.
Every bit crosses every intermediate site. All source slots precede
all destination slots. Over pairs of hops the leading two bits
increment, while all n bits are retained and each changes repeatedly.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
set_option Elab.async false
set_option maxHeartbeats 1800000

def lag (n : Nat) := 4*((n+2)/4)+1
def site (n m : Nat) := lag n*m
def date (n m k : Nat) := site n m+k
def bit (x : Row) (n m k : Nat) := read x (site n m) k

variable {x y : Row} {n k : Nat}

theorem short (n : Nat) : n≤lag n ∧ lag n≤n+3 ∧ lag n%4=1 ∧ lag n%2=1 := by
  unfold lag
  omega

theorem next (n m : Nat) : site n (m+1)=site n m+lag n := by rw [site,site,Nat.mul_succ]

theorem ordered (l : k<n) (m j : Nat) : date n m k<date n (m+1) j := by
  have p := short n
  rw [date,date,next]
  omega

theorem transported (x : Row) (n m k : Nat) :
    run (flip (run x (date n m k)) (site n m)) (lag n) (site n (m+1))≠bit x n (m+1) k := by
  rw [bit,next,Int.natCast_add]
  exact sensitive _ _ _ _

theorem pairStep (h : Mark x) (n m : Nat) :
    pair x (site n (2*m))=(pair x 0+m)%4 ∧
    adjacent x (site n (2*m))=(adjacent x 0+3*m)%4 := by
  rw [site,Nat.mul_left_comm (lag n) 2,(value h _).1,(value h _).2,
    lag,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem complete (n m : Nat) (z : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ k,k<n → bit (machine.row w) n m k=z k := by
  obtain ⟨w,l,p⟩ := capacity (site n m) n z
  exact ⟨w,l,fun i a => by rw [built];exact p i a⟩

theorem distinct (a : Mark x) (b : Mark y) (n i j : Nat) :
    (∀ k,k<n → bit x n i k=bit y n i k) ↔
    (∀ k,k<n → bit x n j k=bit y n j k) :=
  retained a b n (site n i) (site n j)

theorem changes (h : Mark x) (n k m : Nat) :
    ∃ i,m≤i ∧ i<m+2^(k+3) ∧ bit x n (i+1) k≠bit x n i k := by
  obtain ⟨j,l,g⟩ := changed h (short n).2.2.2 (site n m) k
  refine ⟨m+j,by omega,by omega,?_⟩
  rw [bit,bit,site,site,Nat.add_assoc,Nat.mul_add,Nat.mul_add (lag n) m j]
  exact g

theorem feedback (h : Mark x) (n k m : Nat) :
    ∃ i,m≤i ∧ i<m+2^(k+3) ∧
      run (flip (run x (date n i k)) (site n i)) 2 (site n i)≠bit x n i (k+2) := by
  obtain ⟨j,l,_,g⟩ := used h (short n).2.2.2 (site n m) k
  refine ⟨m+j,by omega,by omega,?_⟩
  rw [bit,date,site,Nat.mul_add]
  exact g

theorem returns (h : Mark x) (n m : Nat) (l : k<n) :
    bit x n (m+length n) k=bit x n m k := by
  rw [bit,bit,site,site,Nat.mul_add,Nat.mul_comm (lag n) (length n)]
  exact period h _ _ l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
