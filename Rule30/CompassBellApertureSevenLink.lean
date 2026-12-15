import Rule30.CompassBellApertureSevenRounds

/-!
A single tag on the first active cell follows the shifting data.
A consecutive pair identifies the generated instruction. Positions
of both tags are proved throughout the growth of the tape.
-/
namespace Rule30.Watched.Control.Seven.Scan

structure Link (k m d : Nat) (x : Nat) (s : Line) : Prop where
  bound : m≤2^k
  long : d+16≤m
  data : ∀ i : Nat, bit (s (d+i))=x.testBit i
  marks : ∀ i : Nat, tag (s i)=decide (i=d ∨ i=d+12 ∨ i=d+13)
  endBits : ∀ i : Nat, m≤i+2 → bit (s i)=false

variable {k m d x : Nat} {s : Line}

private theorem prev (u : Line) (n i : Nat) (e : n≤i) :
    lag u n i=u (i-n) := if_pos e

theorem Link.one (h : Link k m d x s) (t : Time) (i : Nat) :
    bit (produce t s (d+1+i))=(tick (decide (t≠0)) x).testBit i := by
  cases i with
  | zero =>
    have a : tag (lag s 2 (d+1))=false := by
      rw [lag]
      split
      · rw [h.marks,decide_eq_false (by omega)]
      rfl
    rw [Nat.add_zero,produce,cell,(read _ _).1,a,prev s 1 (d+1) (by omega),
      Nat.add_sub_cancel,h.marks,h.marks,decide_eq_true (by omega : d=d ∨ d=d+12 ∨ d=d+13),
      decide_eq_false (by omega : ¬(d+1=d ∨ d+1=d+12 ∨ d+1=d+13)),tick_zero]
    have e := h.data 0
    rw [Nat.add_zero] at e
    simp only [e,h.data]
    rfl
  | succ i =>
    have a : (tag (s (d+(i+1))) && !(tag (s (d+i)) || tag (s (d+(i+2)))))=false := by
      rw [h.marks,h.marks,h.marks]
      by_cases l : i=11
      · subst i;simp
      by_cases l : i=12
      · subst i;simp
      rw [decide_eq_false (by omega : ¬(d+(i+1)=d ∨ d+(i+1)=d+12 ∨ d+(i+1)=d+13))]
      rfl
    rw [produce,cell,(read _ _).1,prev s 1 _ (by omega),prev s 2 _ (by omega),
      show d+1+(i+1)-2=d+i by omega,show d+1+(i+1)-1=d+(i+1) by omega,
      show d+1+(i+1)=d+(i+2) by omega,a,if_neg (by decide),h.data,h.data,h.data,tick_next]

theorem Link.tags (h : Link k m d x s) (t : Time) (i : Nat) :
    tag (produce t s i)=decide (i=d+1 ∨ i=d+1+12 ∨ i=d+1+13) := by
  rw [produce,cell,(read _ _).2,lag]
  split
  · rw [h.marks];apply Bool.eq_iff_iff.mpr;simp;omega
  rw [decide_eq_false (by omega)]
  rfl

theorem Link.fresh (h : Link k m d x s) (t : Time) {i : Nat} (g : m≤i) :
    produce t s i=0 := by
  have l := h.long
  rw [produce,cell,prev s 1 _ (by omega),prev s 2 _ (by omega),h.marks,h.marks,h.marks,
    h.endBits i (by omega),h.endBits _ (by omega),h.endBits _ (by omega),
    decide_eq_false (by omega : ¬(i-1=d ∨ i-1=d+12 ∨ i-1=d+13))]
  rfl

theorem Link.forward (h : Link k m d x s) (t : Time) :
    Link (k+1) (m+2) (d+1) (tick (decide (t≠0)) x) (produce t s) := by
  have l := h.long
  have b := h.bound
  refine ⟨by rw [Nat.pow_succ];omega,by omega,h.one t,h.tags t,?_⟩
  intro i hi
  rw [h.fresh t (by omega)]
  rfl

theorem Link.signal (h : Link k m d x s) (t : Time) (i : Nat) :
    trip t s i=true ↔ i=d+13 ∧ t=0 ∧ accept x=true := by
  by_cases e : i=d+13
  · subst i
    rw [trip,gate,prev s 1 _ (by omega),prev s 2 _ (by omega),
      show d+13-2=d+11 by omega,show d+13-1=d+12 by omega,h.marks,h.marks,
      h.data,h.data,h.data,accept,request,veto]
    simp [Bool.and_eq_true,and_assoc,and_comm,and_left_comm]
  rw [trip,gate]
  have a : tag (lag s 1 i)=false ∨ tag (s i)=false := by
    rw [lag,h.marks]
    split
    · rw [h.marks];simp;omega
    exact .inl rfl
  rcases a with a|a <;> simp [a,e]

def source (t : Time) (x : Nat) (w : Tape) :=
  ∃ k m d s,Link k m d x s ∧ w=board k m t s

variable {w : Tape} {t : Time}

theorem exits (g : source t x w) (u : t=0) (v : accept x=true) :
    chip.reach 0 w := by
  obtain ⟨k,m,d,s,h,rfl⟩ := g
  have a := h.long
  exact found h.bound (i:=d+13) (by omega) ((h.signal _ _).mpr ⟨rfl,u,v⟩)

theorem Link.step (g : Link k m d x s) (u : t=0 → accept x=false) :
    Progress 0 (board k m t s) 0 (board (k+1) (m+2) (t+1) (produce t s)) := by
  have b (i : Nat) (_ : i<m) : trip t s i=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨_,e,l⟩ := (g.signal _ _).mp a
    rw [u e] at l
    contradiction
  exact refresh g.bound b (g.fresh _ (Nat.le_refl _)) (g.fresh _ (by omega))

theorem continues (g : source t x w) (u : t=0 → accept x=false) :
    ∃ w', Progress 0 w 0 w' ∧ source (t+1) (tick (decide (t≠0)) x) w' := by
  obtain ⟨k,m,d,s,h,rfl⟩ := g
  exact ⟨_,h.step u,_,_,_,_,h.forward _,rfl⟩

end Rule30.Watched.Control.Seven.Scan
