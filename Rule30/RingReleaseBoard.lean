import Rule30.RingReleasePins

/-! At the scheduled depth of a write the whole earlier memory
has returned to its input phase. A fresh word arrives from the east.
Later words remain invisible at both its release and its output. -/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def plan : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let (l,d) := plan j
    let h := width d+l
    (h,d+2^h)

def size (n : Nat) := (plan n).1
def delay (n : Nat) := (plan n).2

def board (f : Program) : Nat → Tape
  | 0 => dark
  | j+1 => add (delay j) (packet (delay j) (f j)) (board f j)

def memory (f : Program) : Nat → Tape
  | 0 => dark
  | j+1 => put (width (delay j)) (tape (packet (delay j) (f j))) (memory f j)

theorem extent (n : Nat) : size (n+1)=width (delay n)+size n := rfl
theorem depth (n : Nat) : delay (n+1)=delay n+2^size (n+1) := rfl

theorem fits (n : Nat) : delay n+1<size (n+1) := by rw [extent,width];omega

theorem later {i j : Nat} (l : i<j) : delay i<delay j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [depth]
    have := Nat.two_pow_pos (size (j+1))
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|h
    · omega
    have := ih h;omega

theorem longer {i j : Nat} (l : i≤j) : size i≤size j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];omega
    have := ih (by omega)
    rw [extent];omega

theorem build (f : Program) (n : Nat) :
    board f (n+1)=put (width (delay n)) (load (delay n) (f n)) (board f n) := by
  rw [board,add,measure];rfl

theorem finite (f : Program) (n i : Nat) (l : size n≤i) : board f n i=false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [extent] at l
    rw [build,put,if_neg (by omega),ih _ (by omega)]

theorem separate (n i : Nat) : ∃x : Program → Bool,
    (x=(fun _ => false) ∨ ∃j<n,∃a,One a ∧ x=(fun f => a (f j))) ∧
    ∀ f g,x f=x g → board f n i=board g n i := by
  induction n generalizing i with
  | zero => exact ⟨_,.inl rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    by_cases p : i<width (delay n)
    · obtain ⟨a,b,h⟩ := literal (delay n) i
      refine ⟨_,.inr ⟨n,by omega,a,b,rfl⟩,fun f g e => ?_⟩
      rw [build,build,left _ _ p,left _ _ p,h _ _ e]
    obtain ⟨x,l,h⟩ := ih (i-width (delay n))
    refine ⟨x,?_,fun f g e => ?_⟩
    · rcases l with b|⟨j,l,h⟩
      · exact .inl b
      exact .inr ⟨j,by omega,h⟩
    rw [build,build,put,put,if_neg p,if_neg p,h _ _ e]

theorem ready (f : Program) (n i : Nat) (l : i<size n) :
    passes (board f n) (delay n) i=memory f n i := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [depth,repeats _ _ _ _ l,board,openWord,measure,memory]
    rw [extent] at l
    by_cases p : i<width (delay n)
    · rw [left _ _ p,left _ _ p]
    rw [put,put,if_neg p,if_neg p,ih _ (by omega)]

theorem exposed (f : Program) (n i : Nat) (l : i<size (n+1)) :
    passes (board f (n+1)) (delay n) i=memory f (n+1) i := by
  rw [←ready _ _ _ l,depth,repeats _ _ _ _ l]

theorem intact (f : Program) {s n t : Nat} (h : s≤n) (e : t≤delay s) (i : Nat) :
    passes (board f n) t (size n-size s+i)=passes (board f s) t i := by
  induction n with
  | zero => rw [show s=0 by omega,Nat.sub_self,Nat.zero_add]
  | succ n ih =>
    by_cases d : s=n+1
    · rw [d,Nat.sub_self,Nat.zero_add]
    have l : s≤n := by omega
    have r : t≤delay n := by
      rcases Nat.eq_or_lt_of_le l with rfl|m
      · exact e
      have := later m;omega
    have b := longer l
    rw [board,show size (n+1)-size s+i=span (delay n) (packet (delay n) (f n))+
      (size n-size s+i) by rw [measure,extent];omega,untouched _ _ _ _ _ r,ih l]

end Rule30.RingRelease
