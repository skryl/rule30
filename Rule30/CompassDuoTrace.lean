import Rule30.CompassDuoControl

/-!
A quiet interval admits a physical display at every tick.
Changing the role names preserves the three occupied sites,
including multiplicities. Every displayed step can be matched
to three bounded-speed moves.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

inductive Same : Bank → Bank → Prop
  | refl (a) : Same a a
  | symm {a b} : Same a b → Same b a
  | trans {a b c} : Same a b → Same b c → Same a c
  | swap (a) : Same a a.swap
  | turn (a) : Same a a.turn
  | flip (a) : Same a a.flip

def Tick (d : Nat) (a b : Bank) :=
  ∃ x v, Same a x ∧ speed d v ∧ Same (shift x v 1) b

structure Display (d : Nat) (a : Bank) (n : Nat) (b : Bank) (f : Nat → Bank) : Prop where
  first : Same (f 0) a
  last : Same (f n) b
  next : ∀ i, i<n → Tick d (f i) (f (i+1))

variable {d n m : Nat} {a b c : Bank} {f g : Nat → Bank}

theorem Same.iff (k : Same a b) (d : Nat) : twice d a ↔ twice d b := by
  induction k with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h j => exact h.trans j
  | swap => exact (symmetric ..).1.symm
  | turn => exact (symmetric ..).2.2.symm
  | flip => exact (symmetric ..).2.1.symm

theorem Display.tail (h : Display d a n b f) (k : Same b c) : Display d a n c f :=
  ⟨h.first,h.last.trans k,h.next⟩

def join (f : Nat → Bank) (n : Nat) (g : Nat → Bank) (i : Nat) :=
  if i≤n then f i else g (i-n)

theorem Display.joined (h : Display d a n b f) (k : Display d b m c g) :
    Display d a (n+m) c (join f n g) := by
  constructor
  · simpa [join] using h.first
  · cases m with
    | zero =>
      simp only [join,Nat.add_zero,if_pos (Nat.le_refl _)]
      exact (h.last.trans k.first.symm).trans k.last
    | succ m => rw [join,if_neg (by omega),Nat.add_sub_cancel_left];exact k.last
  intro i l
  by_cases u : i<n
  · rw [join,join,if_pos (by omega : i≤n),if_pos (by omega : i+1≤n)]
    exact h.next i u
  by_cases y : i=n
  · subst i
    rw [join,join,if_pos (Nat.le_refl _),if_neg (by omega : ¬n+1≤n),Nat.add_sub_cancel_left]
    obtain ⟨x,v,p,q,r⟩ := k.next 0 (by omega)
    exact ⟨x,v,h.last.trans (k.first.symm.trans p),q,r⟩
  rw [join,join,if_neg (by omega : ¬i≤n),if_neg (by omega : ¬i+1≤n),
    show i+1-n=i-n+1 by omega]
  exact k.next _ (by omega)

theorem add (x v : Bank) (t : Nat) : shift (shift x v t) v 1=shift x v (t+1) := by
  simp [shift,Int.mul_add,Int.add_assoc]

theorem Path.display (k : Path d a n b) :
    ∃ f, Display d a n b f ∧ ∀ i, i≤n → ¬twice d (f i) := by
  induction k with
  | @leg a n b v h g q =>
    subst b
    refine ⟨shift a v,⟨?_,.refl _,?_⟩,fun i j => quiet (g i j)⟩
    · simpa [shift] using Same.refl a
    intro i _
    exact ⟨_,v,.refl _,h,by rw [add];exact .refl _⟩
  | @thenDo a t b u c _ _ ih jh =>
    obtain ⟨f,h,i⟩ := ih
    obtain ⟨g,k,l⟩ := jh
    refine ⟨_,h.joined k,?_⟩
    intro j p
    rw [join]
    split
    · exact i _ (by assumption)
    exact l _ (by omega)
  | swap _ ih =>
    obtain ⟨_,h,i⟩ := ih
    exact ⟨_,h.tail (.swap _),i⟩
  | flip _ ih =>
    obtain ⟨_,h,i⟩ := ih
    exact ⟨_,h.tail (.flip _),i⟩
  | turn _ ih =>
    obtain ⟨_,h,i⟩ := ih
    exact ⟨_,h.tail (.turn _),i⟩

end Rule30.Rotor.Front.Pair.Compass.Duo
