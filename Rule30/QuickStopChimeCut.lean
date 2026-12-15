import Rule30.QuickStopChimeInput

/-! Multiple one-row changes are represented by the bits of a
single mask. A light-cone argument transfers the western guard
through the next return. The eastern replay uses the altered bits. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Port.Queue (driveFrom protected_until)

def modify (x : Row) (mask : Nat) : Row :=
  fun i => if i≤0 then x i else x i ^^ mask.testBit (i-1).toNat

def restart (x : Row) (d mask t : Nat) :=
  if t<d then run x t else run (modify (run x d) mask) (t-d)

def after (z d mask t : Nat) :=
  driveFrom (driveFrom z 0 d ^^^ mask) d (t-d)

variable {x : Row} {n z d k t mask : Nat}

theorem noEdit (x : Row) : modify x 0=x := by
  funext i
  simp [modify]

theorem change (x : Row) (i : Nat) :
    modify x (2^i)=Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip x (1+↑i) := by
  funext j
  unfold modify Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip
  by_cases p : j≤0
  · rw [if_pos p,if_neg (by omega)]
  rw [if_neg p,Nat.testBit_two_pow]
  by_cases u : j=1+↑i
  · rw [if_pos u,decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg u,decide_eq_false (by omega),Bool.xor_false]

theorem offset (x : Row) (m : d≤t) :
    restart x d mask t=run (modify (run x d) mask) (t-d) :=
  if_neg (Nat.not_lt_of_le m)

private theorem roll (h : Upper x (n+k) z)
    (g : ∀ j<k,run x j 0=(0x7c3:Nat).testBit ((t+j)%11)) :
    Upper (run x k) n (driveFrom z t k) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1)=n+1+k by omega] at h
    have f := (ih h (fun j a => g _ (by omega))).step
    rw [g k (by omega)] at f
    exact f

theorem lookBack (a : Primed x) (h : Upper x (n+t) z)
    (p : ∀ j<k,issued x j=false) (l : t≤11*k) :
    Upper (run x t) n (driveFrom z 0 t) :=
  roll h (fun j v => by rw [Nat.zero_add];exact (protected_until a p j (by omega)).1)

private theorem revise (h : Upper x n z) :
    Upper (modify x mask) n (z ^^^ mask) := by
  intro i u
  rw [modify,if_neg (by omega),h _ u,Nat.testBit_xor,
    show ((1:Int)+↑i-1).toNat=i by omega]

theorem agree (x : Row) (m : d≤11*k) (l : mask%2^(20+11*k-d)=0) (u : t≤11*k)
    (i : Int) (h : i≤20) : restart x d mask t i=run x t i := by
  by_cases r : t<d
  · rw [restart,if_pos r]
  rw [offset _ (by omega)]
  have y : run (modify (run x d) mask) (t-d) i=run (run x d) (t-d) i := by
    apply light_cone
    intro j _ p
    rw [modify]
    split
    · rfl
    have e := congrArg (fun a : Nat => a.testBit (j-1).toNat) l
    simp only [Nat.testBit_mod_two_pow,Nat.zero_testBit,decide_eq_true
      (show (j-1).toNat<20+11*k-d by omega),Bool.true_and] at e
    rw [e,Bool.xor_false]
  rw [y,←run_add,Nat.add_sub_of_le (by omega)]

theorem transfer (a : Primed x) (h : Upper x (n+11*k) z)
    (p : ∀ j<k,issued x j=false) (m : d≤11*k) (l : mask%2^(20+11*k-d)=0) :
    Primed (restart x d mask (11*k)) ∧
    Upper (restart x d mask (11*k)) n (after z d mask (11*k)) ∧
    ∀ u<11*k,restart x d mask u 3=idle u := by
  have g := a.visit p
  refine ⟨⟨?_,?_⟩,?_,fun u f => (agree x m l (t:=u) (by omega) _ (by decide)).trans (a.running p f)⟩
  · intro i
    rw [agree x m l (Nat.le_refl _) _ (by omega),g.1]
  · rw [←g.2]
    apply Twenty.equal_mod
    intro j b
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,
      agree x m l (Nat.le_refl _) _ (by omega)]
  have y : Upper x (n+(11*k-d)+d) z := by rw [Nat.add_assoc,Nat.sub_add_cancel m];exact h
  have w := roll y (t:=0) (fun j v => by
    rw [Nat.zero_add]
    exact (protected_until a p j (by omega)).1)
  rw [offset _ m,after]
  apply roll (revise w)
  intro j b
  have f := agree x m l (t:=d+j) (by omega) 0 (by decide)
  rw [offset x (by omega),Nat.add_sub_cancel_left] at f
  rw [f]
  exact (protected_until a p _ (by omega)).1

end Rule30.Quick.Stop.Free.Port.Chime
