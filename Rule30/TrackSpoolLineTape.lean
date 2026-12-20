import Rule30.TrackSpoolLine

/-! The literal cursor and tapes on the mixed line. The phase-zero
script for a single zero equals its phase-four script. The change
of phase remains observable at the cursor. -/
namespace Rule30.TrackSpool.Line
open DoubleRelay.Bobbin
set_option Elab.async false

theorem shift (d k : Nat) (b y : Bool) :
    Lanes.text (phase d k b) y (data d k b)=Lanes.text true y (data d k b) := by
  have same (n : Nat) : Lanes.text false y (Choice.zeros n)=Lanes.text true y (Choice.zeros n) := by
    induction n with
    | zero => cases y <;> rfl
    | succ n ih =>
      rw [show Choice.zeros (n+1)=[false]++Choice.zeros n from rfl,
        Lanes.text_append,Lanes.text_append,ih]
      cases y <;> rfl
  rw [phase]
  split
  · rfl
  rename_i e
  have h : ¬k≤d+1 := fun p => e (decide_eq_true (Or.inl p))
  cases b
  · rw [data,stock,if_neg h,show letters 0=[] from rfl,List.append_nil,if_neg Bool.false_ne_true]
    exact same _
  rfl

theorem tape (d k : Nat) (b y : Bool) :
    Code.epoch (source d b) (2*k+y.toNat)=
      (⟨Weave.slot (phase d k b), Lanes.text true y (data d k b)⟩ : Window.Config) := by
  rw [←shift]
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,epoch];rfl
  rw [Bool.toNat_true,Code.epoch,epoch,Weave.first];rfl

theorem sizes (d k : Nat) :
    0<scale d k ∧ reserve d k≤2*scale d k ∧ (0<reserve d k ↔ k<stop d) := by
  rw [reserve,scale]
  split
  · have p := Depth.sizes d k
    unfold stop
    omega
  have a := (Depth.sizes (d+1) k).1
  split
  · have b : 2^(3*d+3-k) ≤ Depth.live (d+1) k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have c := Nat.two_pow_pos (3*d+3-k)
    omega
  omega

theorem measure (n : Nat) (y p : Bool) :
    (Lanes.text true y (if p then letters n else Choice.zeros n)).length=
      Depth.span y p*n := by
  rw [←Depth.tiles,width]
  cases p <;> cases y <;> rfl

theorem length (d k : Nat) (b y : Bool) :
    (Code.epoch (source d b) (2*k+y.toNat)).tape.length=
      (if b then Depth.span y true*scale d k else Depth.span y false*reserve d k)+
        Depth.span y true*stock d k := by
  have a := measure (stock d k) y true
  rw [if_pos rfl] at a
  rw [tape,data,Lanes.text_append,List.length_append,a]
  cases b
  · exact congrArg (·+_) (measure (reserve d k) y false)
  exact congrArg (·+_) (measure (scale d k) y true)

theorem empty (d k : Nat) (b y : Bool) :
    (Code.epoch (source d b) (2*k+y.toNat)).tape=[] ↔ b=false ∧ stop d≤k := by
  rw [←List.length_eq_zero_iff,length]
  have s := sizes d k
  have e : stop d≤k → stock d k=0 := by
    unfold stop stock
    intro h;rw [if_neg (by omega)]
  cases b <;> cases y <;>
    simp only [Depth.span,Bool.false_eq_true,↓reduceIte,Bool.true_eq_false,true_and,false_and,iff_false] <;> omega

theorem emptyPass (d e : Nat) (b : Bool) :
    (Code.epoch (source d b) e).tape=[] ↔ b=false ∧ 2*stop d≤e := by
  rcases show e=2*(e/2)+false.toNat ∨ e=2*(e/2)+true.toNat by simp;omega with h|h
  · have p := empty d (e/2) b false
    rw [←h] at p
    rw [p,and_congr_right_iff];intro _;omega
  have p := empty d (e/2) b true
  rw [←h] at p
  rw [p,and_congr_right_iff];intro _;omega

theorem halt (d : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (source d b) ↔ b=false := by
  rw [Code.boundary]
  constructor
  · rintro ⟨n,h⟩
    exact ((emptyPass _ _ _).mp h).1
  intro h
  exact ⟨2*stop d,(emptyPass _ _ _).mpr ⟨h,Nat.le_refl _⟩⟩

end Rule30.TrackSpool.Line
