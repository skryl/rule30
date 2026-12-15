import Rule30.TransitSpoolChoices

/-!
One timetable for all program words. Its event indices depend on
the number of commands and the length of the protected strip only.
-/
namespace Rule30.Transit.Spool

structure Table (k n : Nat) where
  m : Nat
  p : Family
  atIndex : Nat → Nat
  room : ∀ i, i≤n → atIndex i<m
  later : ∀ i j, i<j → j≤n → atIndex i<atIndex j
  fixed : ∀ i, i≤n → ∀ w, w<2^n →
    shade k m (p w) (atIndex i)=shade k m (p w) (atIndex 0)
  data : ∀ i, i≤n → ∀ w, (op m (p w) (atIndex i)).b=total w i

def table (k n : Nat) : Table k n := by
  let d := palette k n
  let m := d*n+1
  let p := family k n m m
  let f := tag k n m p
  let r := choose f d m n
  let address := atRank f r m
  have bound : n<count f r m := supplied (fun i _ => bounded k n m p i) (Nat.lt_succ_self _)
  have read (i : Nat) (l : i≤n) :
      address i<m ∧ f (address i)=r ∧ count f r (address i)=i :=
    ranked (Nat.lt_of_le_of_lt l bound)
  refine ⟨m,p,address,fun i l => (read i l).1,
    fun _ _ h l => ordered h (Nat.lt_of_le_of_lt l bound),?_,?_⟩
  · intro i l w u
    exact sameShade (v:=p) (k:=k) (n:=n) ((read i l).2.1.trans
      (read 0 (Nat.zero_le _)).2.1.symm) u
  intro i l w
  have h : rank k n m p (address i)=i := by
    change count f (f (address i)) (address i)=i
    rw [(read i l).2.1,(read i l).2.2]
  exact (programmed (Nat.le_refl m) (read i l).1 k n w).trans (congrArg (total w) h)

namespace Table

variable {k n i j w : Nat} (s : Table k n)

def date (q : Nat) := time s.m (s.atIndex q)
def tick (q : Nat) := s.date q-s.date 0
def height := 2*s.date n

theorem increase (b : i<j) (l : j≤n) : s.date i<s.date j :=
  Nat.succ_lt_succ (HeadRelay.later (s.later i j b l) (s.room j l))

theorem progress (b : i≤j) (l : j≤n) : s.date i≤s.date j := by
  rcases Nat.eq_or_lt_of_le b with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_lt (s.increase e l)

theorem sum (l : i≤n) : s.date 0+s.tick i=s.date i :=
  Nat.add_sub_of_le (s.progress (Nat.zero_le i) l)

theorem zero : s.tick 0=0 := Nat.sub_self _

theorem strict (b : i<j) (l : j≤n) : s.tick i<s.tick j := by
  have := s.increase b l
  have := s.sum l
  have := s.sum (by omega : i≤n)
  omega

end Table
end Rule30.Transit.Spool
