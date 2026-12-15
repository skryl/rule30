import Rule30.WatchHeadCanalRepetitionTransmission

/-! No timing information enters the receiver. A failure to repeat
the same cell after thirteen ticks is enough to detect the output. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
variable {a b c : Bool} {d j : Int} {x z : Row} {y : Nat → Row} {s n t k : Nat}

theorem outside (d : Int) (a b c u v w : Bool) (i : Int)
    (l : i < d+44 ∨ d+46 < i) : board d a b c i = board d u v w i := by
  have h : ∀ a b c : Bool, word a b c < 2^57 := by decide +kernel
  have g : ∀ j : Fin 57, j.val < 43 ∨ 45 < j.val → ∀ a b c : Bool,
      (word a b c).testBit j.val = (word false false false).testBit j.val := by
    decide +kernel
  simp only [board,lay]
  split
  · rfl
  rename_i q
  let r := (i-d-1).toNat
  by_cases m : r < 57
  · have e := g ⟨r,m⟩ (by dsimp; unfold r; omega)
    exact (e a b c).trans (e u v w).symm
  rw [←Nat.mod_eq_of_lt (h a b c),←Nat.mod_eq_of_lt (h u v w),
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false m,
    Bool.false_and,Bool.false_and]

def Broken (y : Nat → Row) (j : Int) (k : Nat) :=
  13 ≤ k ∧ y (k-13) j = true ∧ y k j = false ∧
  ∀ t, t+13 < k → y (t+13) j = y t j

def Failed (y : Nat → Row) (j : Int) := ∃ t, y (t+13) j ≠ y t j

theorem Broken.fails (h : Broken y j k) : Failed y j := by
  obtain ⟨r,e,p,_⟩ := h
  exact ⟨k-13,by rw [Nat.sub_add_cancel r,p,e]; decide⟩

theorem Start.west (u : Start y d a b c) (n : Nat) :
    Lower (y 0) (d-41*↑n) (11+n) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.add_zero]
    intro i
    rw [u _ (by omega),board,lower]
  | succ n ih =>
    rw [show d-41*↑(n+1:Nat)=d-41*↑n-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem Follows.clocked (f : Follows y d) (u : Start y d a b c) (n t : Nat)
    (v : ∀ r < t, ¬hit (y r) (d-41*↑n)) :
    Lower (y t) (d-41*↑n) (11+n+t) := by
  induction t with
  | zero => exact u.west n
  | succ t ih =>
    have q := (ih (fun r h => v _ (by omega))).next (v t (by omega))
    intro i
    rw [f t _ (by omega),←Nat.add_assoc]
    exact q i

theorem Follows.rhythm (f : Follows y d) (u : Start y d a b c)
    (v : Within false a b c) (n t : Nat) :
    y t (d-41*↑n)=clock (11+n+t) :=
  (f.clocked u n t fun r _ => f.quiet u v n r).current

theorem Follows.missing (f : Follows y d) (u : Start y d a b c)
    (v : Within true a b c) (n : Nat) : Broken y (d-41*↑n) (sendsAt n+1) := by
  obtain ⟨h,g⟩ := f.recover u v n
  have r (t : Nat) (l : t ≤ sendsAt n) :
      y t (d-41*↑n) = clock (11+n+t) :=
    (f.clocked u n t fun i m => (Receipt.first ⟨h,g⟩).2 i (by omega)).current
  refine ⟨by unfold sendsAt; omega,?_,?_,?_⟩
  · rw [r _ (by omega),clock,show (11+n+(sendsAt n+1-13))%13=12 by unfold sendsAt; omega]
    decide
  · have e := h.1 1
    rw [Int.natCast_one] at e
    rw [f _ _ (by omega),step,e,h.now.1,h.now.2]
    decide
  intro t l
  rw [r _ (by omega),r _ (by omega),clock,clock,show (11+n+(t+13))%13=(11+n+t)%13 by omega]

/-- Corrects one arbitrary data error. One detector works at any
number of links, including the sender itself. -/
theorem Follows.correct (f : Follows y d) (u : Start y d a b c)
    {v : Bool} (h : Within v a b c) (n : Nat) :
    Failed y (d-41*↑n) ↔ v=true := by
  cases v with
  | false =>
    refine ⟨?_,fun e => by contradiction⟩
    rintro ⟨t,k⟩
    apply False.elim
    apply k
    rw [f.rhythm u h, f.rhythm u h, clock, clock,
      show (11+n+(t+13))%13=(11+n+t)%13 by omega]
  | true => exact ⟨fun _ => rfl, fun _ => (f.missing u h n).fails⟩

theorem receiver {v : Bool} (h : Within v a b c) (n : Nat) :
    Failed (run (board (41*↑n) a b c)) 0 ↔ v=true := by
  have u : Start (run (board (41*↑n) a b c)) (41*↑n) a b c := fun _ _ => rfl
  simpa only [Int.sub_self] using (ordinary _ _).correct u h n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Repetition
