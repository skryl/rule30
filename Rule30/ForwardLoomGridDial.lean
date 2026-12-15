import Rule30.ForwardLoomGridDate

/-! Dial with varying probe ranks. The bit changed by a trial
is determined by rank minus order minus four. Process those bits
from low to high. -/
namespace Rule30.ForwardLoom.Grid.Dial
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open ForwardLoom.Dial (Trial read put fitted)
open Lens (factor)

structure Sample where
  rank : Nat
  test : Trial

def valid (a : Sample) := a.test.valid a.rank
def bit (a : Sample) := a.rank-a.test.order-4
def before (a b : Sample) := bit b<bit a
def clear (xs : List Sample) := (∀a∈xs,valid a) ∧ xs.Pairwise before

variable (c : Clock)

def write (a : Sample) := put c a.rank a.test
def compile (xs : List Sample) := xs.foldr (write c) 0

private theorem shift (k m d : Nat) :
    factor (m+2^k)*d=factor m*d+2^(k+4)*d := by
  rw [factor,factor,Nat.mul_add,←Nat.add_assoc,Nat.add_mul,Nat.pow_add,Nat.mul_comm 16 (2^k)]

theorem stable {a b : Sample} (h : before a b) (g : valid b) (m : Nat) :
    read c b.rank (write c a m) b.test=read c b.rank m b.test := by
  rw [write,put]
  split
  · rfl
  obtain ⟨_,v,e,_⟩ := g
  have z : b.rank<bit a+4+b.test.order := by unfold before bit at *;omega
  rw [ForwardLoom.Dial.read,ForwardLoom.Dial.read,shift]
  have p : 2^(bit a+4)*b.test.date=2^(bit a+4+b.test.order)*v := by
    rw [e,←Nat.mul_assoc,←Nat.pow_add]
  unfold bit at p z
  rw [p,c.periodic _ _ _ _ (c.decreasing z)]

theorem sound {xs : List Sample} (h : clear xs) :
    ∀a∈xs,read c a.rank (compile c xs) a.test=a.test.value := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨g,p⟩ := h
    obtain ⟨b,t⟩ := List.pairwise_cons.mp p
    intro a ha
    rw [compile,List.foldr_cons,←compile]
    rcases List.mem_cons.mp ha with e|l
    · subst a;exact fitted c _ (g x (by simp)) _
    rw [stable c (b _ l) (g a ha)]
    exact ih ⟨fun y w => g _ (List.mem_cons_of_mem _ w),t⟩ a l

def series (f : Nat → Sample) (k : Nat) := (List.range k).map f

theorem seriesAt (f : Nat → Sample) {i k : Nat} (l : i<k) : f i∈series f k :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr l,rfl⟩

theorem ofSeries {f : Nat → Sample} {k : Nat} {a : Sample} (l : a∈series f k) :
    ∃i,i<k ∧ a=f i := by
  obtain ⟨i,p,e⟩ := List.mem_map.mp l
  exact ⟨_,List.mem_range.mp p,e.symm⟩

theorem seriesClear {f : Nat → Sample} {k : Nat}
    (v : ∀i<k,valid (f i))
    (p : ∀i j,i<j → j<k → before (f i) (f j)) : clear (series f k) := by
  constructor
  · intro a h
    obtain ⟨i,l,rfl⟩ := ofSeries h
    exact v _ l
  rw [series,List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem (fun {i j} _ b h => p i j h (List.mem_range.mp b))

theorem join {xs ys : List Sample} (x : clear xs) (y : clear ys)
    (u : ∀a∈xs,∀b∈ys,before a b) : clear (xs++ys) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨x.2,y.2,u⟩⟩
  intro a h
  exact (List.mem_append.mp h).elim (x.1 a) (y.1 a)

end Rule30.ForwardLoom.Grid.Dial
