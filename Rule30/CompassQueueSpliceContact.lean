import Rule30.CompassQueueSpliceWall
import Rule30.CompassQueueState

/-! With an aligned seed the clearance references reduce to the seed
itself. A contact is the first difference from the seed. The two
subsequent waits and reads distinguish one, zero and empty. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
open Pulse (Word)
open CTS (Program)
variable (s : Splice)

theorem reference (h : s.E=0) (j : Nat) (i : Int) (hi : s.tap j<i) :
    s.row (s.shift j) i=s.u i := by
  simpa only [shift,h,Nat.zero_add,Nat.mul_one,Nat.sub_zero,s.zero]
    using s.periodic 0 j 1 i hi

theorem polarity (h : s.E=0) (x : Row) (j : Nat) :
    s.read j x=(x (s.tap j) ^^ s.u (s.tap j)) := by
  rw [read,s.reference h _ _ (s.decrease j)]

theorem equality (h : s.E=0) (j : Nat) (x : Row) :
    s.clear j x=true ↔ s.matchesAt x s.u j=true := by
  rw [clear,s.band,s.band]
  exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ =>
    by rw [s.reference h _ _ hi]

theorem unique (x : Row) {j k : Nat} (a : s.touch x j) (b : s.touch x k)
    (h : s.E=0) : j=k := by
  have l := (s.band ..).mp ((s.equality h _ _).mp a.1)
  have r := (s.band ..).mp ((s.equality h _ _).mp b.1)
  rcases Nat.lt_trichotomy j k with w|w|w
  · have z := a.2
    rw [s.polarity h,r _ (s.decreasing w) (Int.le_of_lt (s.below _)),Bool.xor_self] at z
    contradiction
  · exact w
  have z := b.2
  rw [s.polarity h,l _ (s.decreasing w) (Int.le_of_lt (s.below _)),Bool.xor_self] at z
  contradiction

def Pop (x : Row) (j : Nat) (b : Option Bool) (t : Nat) : Prop :=
  s.touch x j ∧ ∃ a, s.q.First x (s.clear j) a ∧
    let y := s.q.after x a
    if s.read (j+1) y then
      ∃ c, s.q.First y (s.clear (j+1)) c ∧ t=a+c ∧
        b=(if s.read (j+2) (s.q.after y c) then none else some false)
    else t=a ∧ b=some true

theorem uniquePop (h : s.E=0) {x : Row} {j k : Nat} {b c : Option Bool} {t u : Nat}
    (a : s.Pop x j b t) (v : s.Pop x k c u) : j=k ∧ b=c ∧ t=u := by
  have e := s.unique _ a.1 v.1 h
  subst k
  obtain ⟨_,r,p,f⟩ := a
  obtain ⟨_,r',g,m⟩ := v
  have d := s.q.firstUnique p g
  subst r'
  dsimp only at f m
  split at f
  · rename_i z
    rw [if_pos z] at m
    obtain ⟨i,pi,rfl,rfl⟩ := f
    obtain ⟨l,pl,rfl,rfl⟩ := m
    rw [s.q.firstUnique pi pl]
    exact ⟨rfl,rfl,rfl⟩
  rename_i z
  rw [if_neg z] at m
  rw [f.1,f.2,m.1,m.2]
  exact ⟨rfl,rfl,rfl⟩

def deck (j : Nat) (w : Word) := s.row (launch j w)

theorem touched (h : s.E=0) (j : Nat) (w : Word) :
    s.touch (s.deck j w) j := by
  apply s.tagged (m:=body w/2)
  rw [h,Nat.zero_add,formula,twice]

theorem cleared (h : s.E=0) {j n : Nat} (a : 2^j ∣ n) :
    s.q.First (s.row n) (s.clear j) (2^j) :=
  s.firstClear (by rw [h,Nat.zero_add];exact a)

theorem silent (h : s.E=0) {j k : Nat} (w : Word) (a : k<j) :
    s.read k (s.deck j w)=false := by
  have v := (s.band ..).mp ((s.equality h _ _).mp (s.touched h j w).1)
  rw [s.polarity h,v _ (s.decreasing a) (Int.le_of_lt (s.below _)),Bool.xor_self]

theorem advance (j : Nat) (b : Bool) (w : Word) :
    s.q.after (s.deck j (b::w)) (skip j b)=s.deck (j+3) w := by
  rw [deck,←s.add,pop,deck]

theorem symbol (h : s.E=0) (j : Nat) (b : Bool) (w : Word) :
    s.Pop (s.deck j (b::w)) j (some b) (skip j b) := by
  refine ⟨s.touched h ..,2^j,s.cleared h (aligned ..),?_⟩
  dsimp only
  cases b
  · have a : s.q.after (s.deck j (false::w)) (2^j)=
        s.row (2^(j+1)*(2*(1+2*body w)+1)) := by rw [deck,←s.add,pause]
    have u : s.q.after (s.q.after (s.deck j (false::w)) (2^j)) (2^(j+1))=
        s.deck (j+3) w := by rw [←s.q.plus];exact s.advance ..
    rw [show s.read (j+1) (s.q.after (s.deck j (false::w)) (2^j))=true by
      rw [a];exact (s.tagged _ _ (1+2*body w) (by rw [h,Nat.zero_add])).2,if_pos rfl]
    refine ⟨2^(j+1),?_,rfl,?_⟩
    · rw [a];exact s.cleared h (Nat.dvd_mul_right ..)
    rw [u,s.silent h _ (by omega),if_neg (by decide)]
  rw [show s.q.after (s.deck j (true::w)) (2^j)=s.deck (j+3) w from s.advance ..,
    s.silent h _ (by omega),if_neg (by decide)]
  exact ⟨rfl,rfl⟩

theorem endMark (h : s.E=0) (j : Nat) :
    s.Pop (s.deck j []) j none (skip j false) := by
  have a (i : Nat) : s.q.after (s.deck i []) (2^i)=s.deck (i+1) [] := by
    rw [deck,←s.add,deck,vacant,vacant,repeated]
  refine ⟨s.touched h ..,2^j,s.cleared h (aligned ..),?_⟩
  dsimp only
  rw [a,(s.touched h ..).2,if_pos rfl]
  refine ⟨2^(j+1),s.cleared h (aligned ..),rfl,?_⟩
  rw [a,(s.touched h ..).2,if_pos rfl]

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice
