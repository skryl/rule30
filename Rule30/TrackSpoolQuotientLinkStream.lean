import Rule30.TrackSpoolQuotientLink

/-!
Within one input block exactly one of four slots can carry a marker.
The second observation in that slot either reuses the first marker
or is blank. The earlier readout is already the full input tape to
the second divide order, with the same slot boundaries.
-/
namespace Rule30.TrackSpool.Quotient.Link

inductive Key where
  | hold | single | odd | pair
  deriving DecidableEq, Repr

structure Cell where
  key : Key
  lit : Bool
  deriving DecidableEq, Repr

def Key.rank : Key → R
  | .hold => 2
  | .single => 4
  | .odd => 6
  | .pair => 0

def Key.keep (k : Key) := decide (k≠.hold)

def Cell.move (c : Cell) (q : R) :=
  if c.key=.hold then shift c.lit q else q

def Cell.hit (c : Cell) (q : R) := c.lit && decide (c.move q=c.key.rank)
def Cell.out (c : Cell) (q : R) := c.hit q && c.key.keep

def row (b : Bool) : List Cell := [⟨.hold,b⟩,⟨.single,b⟩,⟨.odd,b⟩,⟨.pair,b⟩]
def strip (w : Tape) := w.flatMap row

def axis (final : Bool) (q : R) : List Cell → Tape
  | [] => []
  | c::cs => (if final then c.out q else c.hit q) :: axis final (c.move q) cs

def walk (q : R) : List Cell → R
  | [] => q
  | c::cs => walk (c.move q) cs

def a (q : R) (v : List Cell) := axis false q v
def b (q : R) (v : List Cell) := axis true q v

theorem axis_size (f : Bool) (q : R) (v : List Cell) : (axis f q v).length=v.length := by
  induction v generalizing q with
  | nil => rfl
  | cons c v ih => rw [axis,List.length_cons,ih,List.length_cons]

theorem strip_size (w : Tape) : (strip w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [strip,List.flatMap_cons,List.length_append,show (row x).length=4 by rfl,
      List.length_cons]
    unfold strip at ih
    omega

theorem join (f : Bool) (q : R) (u v : List Cell) :
    axis f q (u++v)=axis f q u ++ axis f (walk q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,axis,axis,walk,List.cons_append,ih]

theorem walk_append (q : R) (u v : List Cell) :
    walk q (u++v)=walk (walk q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,walk,walk,ih]

set_option maxHeartbeats 1000000 in
theorem tick : ∀q x,
    let r := shift x q
    let u := a q (row x)
    walk q (row x)=r ∧
    left r=left q ∧ right r=right q ∧
    first r=next (left q) (first q) x ∧
    u.count true=(if pay (left q) (first q) x then 1 else 0) ∧
    second r=debt (right q) (second q) u ∧
    b q (row x)=sift (right q) (second q) u := by decide +kernel

theorem cascade (q : R) (w : Tape) :
    (a q (strip w)).count true=(sift (left q) (first q) w).count true ∧
    b q (strip w)=sift (right q) (second q) (a q (strip w)) := by
  induction w generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨m,l,r,f,n,s,z⟩ := tick q x
    obtain ⟨u,v⟩ := ih (shift x q)
    rw [show strip (x::w)=row x ++ strip w by rfl]
    have y : a q (row x ++ strip w)=a q (row x) ++ a (shift x q) (strip w) := by
      rw [a,join,m];rfl
    rw [y,sift,List.count_append,n,u,l,f,List.count_cons,Nat.add_comm]
    constructor
    · cases pay (left q) (first q) x <;> rfl
    have y' : b q (row x ++ strip w)=b q (row x) ++ b (shift x q) (strip w) := by
      rw [b,join,m];rfl
    rw [y',sift_append,v,r,s,z]

theorem pair (w : Tape) :
    let u := a (enter w) (strip w)
    let v := b (enter w) (strip w)
    u.count true=division (w.count true) ∧ v=thin u ∧
    v.count true=division (division (w.count true)) := by
  obtain ⟨l,r,p,q⟩ := initial w
  obtain ⟨m,n⟩ := cascade (enter w) w
  rw [l,p] at m
  have h := m.trans (divided w)
  rw [r,q,←h] at n
  change b (enter w) (strip w)=thin (a (enter w) (strip w)) at n
  exact ⟨h,n,n ▸ (by rw [divided,h])⟩

end Rule30.TrackSpool.Quotient.Link
