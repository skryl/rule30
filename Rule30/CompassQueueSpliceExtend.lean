import Rule30.CompassQueueSpliceContact

/-! Append on the recalibrated carrier. Scan to empty, take the
specified number of clearances and stop at the first return to the
band seen just after the pop. No new clock is installed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
open Pulse (Word)
variable (s : Splice)

inductive Search (s : Splice) : Row → Nat → Nat → Prop
  | stop {x j t} : s.Pop x j none t → Search s x j t
  | more {x j b t k u} : s.Pop x j (some b) t → Search s (s.q.after x t) k u →
      Search s x k (t+u)

def Marks (j : Nat) : Nat → Row → Nat → Prop
  | 0, _, t => t=0
  | m+1, x, t =>
    ∃ u d, s.q.First x (s.clear j) u ∧ t=u+d ∧ Marks j m (s.q.after x u) d

def Restore (x : Row) (k : Nat) (y : Row) (t : Nat) :=
  s.q.First y (fun z => s.matchesAt z x k) t

def Extend (x : Row) (m t : Nat) : Prop :=
  if m=0 then t=0 else
    ∃ k a e r, s.Search x k a ∧ s.Marks (k+1) (m-2) (s.q.after x a) e ∧
      s.Restore x k (s.q.after (s.q.after x a) e) r ∧ t=a+e+r

theorem firstRestore {k n d : Nat} (a : 2^k ∣ n) (b : 0<d) (c : d≤2^k) :
    s.Restore (s.row d) k (s.row n) d := by
  refine ⟨b,?_,?_⟩
  · rw [←s.add,Nat.add_comm,s.period]
    exact a
  intro u hu hi
  rw [←s.add,Bool.eq_false_iff,Ne,s.band]
  intro g
  have z : s.matchesAt (s.row d) (s.row u) k=true := by
    rw [s.band]
    intro i lo up
    rw [←g i lo up]
    obtain ⟨m,rfl⟩ := a
    rw [Nat.add_comm]
    exact s.periodic _ _ _ i lo
  rw [show d=u+(d-u) by omega,s.period] at z
  have := Nat.le_of_dvd (by omega : 0<d-u) z
  omega

theorem measured (h : s.E=0) (j : Nat) (w : Word) (k t : Nat) :
    s.Search (s.deck j w) k t ↔ k=limit j w ∧ launch j w+t=2^(k+2) := by
  induction w generalizing j t with
  | nil =>
    constructor
    · intro z
      cases z with
      | stop a =>
        obtain ⟨rfl,_,rfl⟩ := s.uniquePop h a (s.endMark h j)
        exact ⟨rfl,Panel.ends _⟩
      | more a _ =>
        have := (s.uniquePop h a (s.endMark h j)).2.1
        contradiction
    rintro ⟨rfl,e⟩
    change launch k []+t=2^(k+2) at e
    rw [show t=skip k false by have := Panel.ends k;omega]
    exact .stop (s.endMark h k)
  | cons b w ih =>
    rw [consLimit]
    constructor
    · intro z
      cases z with
      | stop a =>
        have := (s.uniquePop h a (s.symbol h j b w)).2.1
        contradiction
      | more a c =>
        obtain ⟨_,_,rfl⟩ := s.uniquePop h a (s.symbol h j b w)
        rw [s.advance] at c
        rw [←Nat.add_assoc,pop]
        exact (ih ..).mp c
    rintro ⟨rfl,e⟩
    have bnd := (range (j+3) w).2
    have d := pop j b w
    rw [Nat.pow_add 2 _ 2,show 2^2=4 from rfl] at e
    have hi : skip j b≤t := by omega
    rw [←Nat.add_sub_of_le hi]
    exact .more (s.symbol h j b w) (by rw [s.advance,ih,Nat.pow_add 2 _ 2];exact ⟨rfl,by omega⟩)

theorem marks (h : s.E=0) {j n : Nat} (a : 2^j ∣ n) (m t : Nat) :
    s.Marks j m (s.row n) t ↔ t=2^j*m := by
  induction m generalizing n t with
  | zero => simp [Marks]
  | succ m ih =>
    have u := s.cleared h a
    have v := ih (Nat.dvd_add a (Nat.dvd_refl (2^j)))
    rw [Marks,Nat.mul_succ]
    constructor
    · rintro ⟨i,d,p,rfl,r⟩
      have e := s.q.firstUnique p u
      subst i
      rw [←s.add] at r
      rw [(v d).mp r,Nat.add_comm]
    refine fun e => ⟨2^j,2^j*m,u,by omega,?_⟩
    rw [←s.add]
    exact (v _).mpr rfl

theorem exactExtension (h : s.E=0) (j : Nat) (w v : Word) (t : Nat) :
    s.Extend (s.deck j w) (signals v) t ↔ t=2^(limit j w)*body v := by
  rw [Extend]
  split
  · rename_i e
    rw [(emptyCount v).mp e,body,Nat.mul_zero]
  rename_i a
  let k := limit j w
  have p := range j w
  have m := total a k
  have r := s.firstRestore (Nat.dvd_mul_right (2^k) (body v)) p.1 p.2
  constructor
  · rintro ⟨i,b,e,d,g,u,z,rfl⟩
    obtain ⟨rfl,f⟩ := (s.measured h ..).mp g
    rw [deck,←s.add,f,s.marks h (Nat.pow_dvd_pow 2 (Nat.le_succ _))] at u
    subst e
    rw [deck,←s.add,f,←s.add,m] at z
    rw [s.q.firstUnique z r]
    unfold k at m
    omega
  intro e
  have hi : launch j w≤2^(k+2) :=
    Nat.le_trans p.2 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k 2))
  let b := 2^(k+2)-launch j w
  have f := Nat.add_sub_of_le hi
  refine ⟨k,b,2^(k+1)*(signals v-2),launch j w,
    (s.measured h ..).mpr ⟨rfl,f⟩,?_,?_,?_⟩
  · rw [deck,←s.add,show launch j w+b=2^(k+2) from f,
      s.marks h (Nat.pow_dvd_pow 2 (Nat.le_succ _))]
  · rw [deck,←s.add,show launch j w+b=2^(k+2) from f,←s.add,m]
    exact r
  change t=2^k*body v at e
  unfold b
  omega

theorem appended (j : Nat) (w v : Word) :
    s.q.after (s.deck j w) (2^(limit j w)*body v)=s.deck j (w++v) := by
  rw [deck,←s.add,deck,added,Nat.add_comm]

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice
