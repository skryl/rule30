import Rule30.ForwardQuarterPoint
import Rule30.ForwardQuarterLive

/-!
Find one mask discrepancy in a full period and select a nearby
quarter turn. The clock depends on the prefix and the initial
offset. It never depends on the visit number.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (seek)

def mismatch (x : Tape) (p u t : Nat) :=
  pulse x u t ^^ pulse (steps x p) u t

def center (x : Tape) (p u b : Nat) := seek (mismatch x p u) (b+2) p

def base (x : Tape) (p u b : Nat) :=
  let t := center x p u b
  if support (four x u t) (four (steps x p) u t) 0 1 2 then t else t-2

def Dates.offset (d : Dates) (t : Nat) : Dates :=
  ⟨t+d.load,t+d.read,t+d.finish⟩

def clock (x : Tape) (p u b : Nat) :=
  let t := base x p u b
  (pick (four x u t) (four (steps x p) u t)).offset t

structure Burst (x : Tape) (p u b : Nat) (d : Dates) : Prop where
  order : b≤d.load ∧ d.load≤d.read ∧ d.read<d.finish
  duration : d.finish≤d.load+3
  endTime : d.finish≤b+p+4
  next : steps x d.finish u=steps (steps x p) d.load u
  different : pulse x u d.read≠pulse (steps x p) u d.read
  tail : Trail (steps x d.read) u (d.finish-d.read)

variable {x : Tape} {p u b n m i t : Nat} {d : Dates}

/-- The marker of period 2P must have different drive masks at
some corresponding ticks of any two consecutive P-tick blocks. -/
theorem discrepancy (h : Point x (p+p) u) (b : Nat) :
    ∃ i<p, mismatch x p u (b+i)=true := by
  have l := h.room
  by_cases e : ∃ i<p, mismatch x p u (b+i)=true
  · exact e
  have same (i : Nat) (z : i<p) : pulse x u (b+i)=pulse (steps x p) u (b+i) := by
    have a : mismatch x p u (b+i)≠true := fun g => e ⟨i,z,g⟩
    exact (show ∀ a b : Bool,(a ^^ b)≠true → a=b by decide) _ _ a
  have q (i : Nat) (z : i≤p) :
      (steps x (b+i) u ^^ steps (steps x p) (b+i) u)=
      (steps x b u ^^ steps (steps x p) b u) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a := same i (by omega)
      rw [change _ (by omega),change _ (by omega)] at a
      rw [←ih (by omega)]
      exact (show ∀ a b c d : Bool,(a ^^ c)=(b ^^ d) → (c ^^ d)=(a ^^ b) by decide)
        _ _ _ _ a
  have w := q p (Nat.le_refl _)
  rw [Nat.add_comm b p,steps_add,steps_add,←steps_add x p p,h.flip] at w
  exact False.elim ((show ∀ a b : Bool, (b ^^ !a)≠(a ^^ b) by decide) _ _ w)

theorem search (v : Tape) (e : i<n) (a : v (m+i)=true) :
    m≤seek v m n ∧ seek v m n<m+n ∧ v (seek v m n)=true := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    rw [seek]
    split
    next h => exact ⟨Nat.le_refl _,by omega,h⟩
    next h =>
      have l : 0<i := by
        by_cases g : i=0
        · rw [g,Nat.add_zero] at a
          contradiction
        omega
      have f := ih (i:=i-1) (m:=m+1) (by omega) (by rw [show m+1+(i-1)=m+i by omega,a])
      exact ⟨by omega,by omega,f.2.2⟩

theorem located (h : Point x (p+p) u) (b : Nat) :
    let t := base x p u b
    b≤t ∧ t≤b+p+1 ∧ eligible (four x u t) (four (steps x p) u t)=true := by
  obtain ⟨i,e,w⟩ := discrepancy h (b+2)
  let t := center x p u b
  have a : b+2≤t ∧ t<b+2+p ∧ mismatch x p u t=true := search _ e w
  have z : pulse x u t≠pulse (steps x p) u t :=
    (show ∀ x y : Bool,(x ^^ y)=true → x≠y by decide) _ _ a.2.2
  have f := eligible_near _ _ h.room (by omega : 2≤t) z
  unfold base
  dsimp only
  change let l := if support (four x u t) (four (steps x p) u t) 0 1 2 then t else t-2
         b≤l ∧ l≤b+p+1 ∧ eligible (four x u l) (four (steps x p) u l)=true
  dsimp only
  split
  next r => exact ⟨by omega,by omega,by simp [eligible,r]⟩
  next r => exact ⟨by omega,by omega,by simp [eligible,Or.resolve_left f r]⟩

theorem convert_tail (x : Tape) (h : 2≤u) (l : m≤3)
    (e : Tail (four x u t).change n m) :
    Trail (steps x (t+n)) u (t+m-(t+n)) := by
  rcases e with j|⟨j,a⟩|⟨j,a,c⟩
  · exact .inl (by omega)
  · rw [change_at _ h _ (by omega),pulse,←Nat.add_assoc,steps] at a
    exact .inr (.inl ⟨by omega,a⟩)
  rw [change_at _ h _ (by omega),pulse,←Nat.add_assoc,steps] at a
  rw [change_at _ h _ (by omega),pulse,←Nat.add_assoc,steps,steps] at c
  exact .inr (.inr ⟨by omega,a,c⟩)

theorem scheduled (h : Point x (p+p) u) (b : Nat) :
    Burst x p u b (clock x p u b) := by
  let t := base x p u b
  let v := four x u t
  let w := four (steps x p) u t
  let d := pick v w
  have a : b≤t ∧ t≤b+p+1 ∧ eligible v w=true := located h b
  have c : Correct v w d := selected _ _ a.2.2
  obtain ⟨g,i,j,q,_,s,l,_⟩ := c
  have f : 2≤u := Nat.le_trans (by decide) h.room
  unfold v w at q s
  rw [get _ _ _ j,get _ _ _ (by omega)] at q
  rw [change_at _ f _ (by omega),change_at _ f _ (by omega)] at s
  change Burst x p u b (d.offset t)
  exact ⟨by unfold Dates.offset;dsimp;omega,by unfold Dates.offset;dsimp;omega,
    by unfold Dates.offset;dsimp;omega,q,s,convert_tail _ f j l⟩

theorem fixed (h : Point x (p+p) u) (b : Nat) :
    clock (steps x p) p u b=clock x p u b := by
  have d : mismatch (steps x p) p u=mismatch x p u := by
    funext t
    rw [mismatch,mismatch,←steps_add,h.same,Bool.xor_comm]
  have z : center (steps x p) p u b=center x p u b := by rw [center,center,d]
  have v : base (steps x p) p u b=base x p u b := by
    unfold base
    dsimp only
    rw [z,←steps_add,h.opposite,(invariant _ _).2]
  unfold clock
  dsimp only
  rw [v,←steps_add,h.opposite,(invariant _ _).1]

end Rule30.ForwardQuarter
