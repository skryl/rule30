import Rule30.PentaTollSwiftWakeRingCount

/-!
At each doubled ray the adjacent zero makes the Rule 30 update
an XOR. Its other operand is the actual bit two rays to the west.
In every source half-period some tick has a differing operand one
half-period later. At all subsequent samples with that spacing the
operand is precisely the lower digit with a fixed polarity.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {x : Row} {c : State}

def gap (i : Nat) := 5*2^i
noncomputable def Bank.drive (b : Bank x c) (i t : Nat) := ray x t ((b.cell i).site-2)

def Link (b : Bank x c) (i t : Nat) :=
  (b.cell (i+1)).tick≤t ∧ b.drive (i+1) t≠b.drive (i+1) (t+gap i)

theorem double (i : Nat) : gap (i+1)=gap i+gap i := by
  rw [gap,gap,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem Bank.update (b : Bank x c) (i t : Nat) (l : (b.cell i).tick≤t) :
    b.read i (t+1)=(b.drive i t ^^ b.read i t) := by
  have z : ray x t ((b.cell i).site-1)=false := (b.exact i).1.1 t l
  rw [Bank.read,advance,z]
  rfl

theorem Bank.same (b : Bank x c) (i t : Nat) (l : (b.cell i).tick≤t) :
    b.drive i (t+gap i)=b.drive i t := by
  have h := b.flip i (t+1) (by omega)
  rw [show t+1+5*2^i=t+5*2^i+1 by omega,b.update _ _ (by omega),b.update _ _ l,
    b.flip _ _ l] at h
  exact (show ∀ a b c : Bool,(a ^^ !c)=(!(b ^^ c)) → a=b by decide) _ _ _ h

theorem Bank.link (b : Bank x c) (i t : Nat) (l : (b.cell (i+1)).tick≤t) :
    ∃ u,t≤u ∧ u<t+gap i ∧ Link b i u := by
  apply Classical.byContradiction
  intro no
  have eq (u : Nat) (e : t≤u) (v : u<t+gap i) :
      b.drive (i+1) u=b.drive (i+1) (u+gap i) :=
    Classical.byContradiction (fun bad => no ⟨u,e,v,by omega,bad⟩)
  have invariant (n : Nat) (h : n≤gap i) :
      (b.read (i+1) (t+n) ^^ b.read (i+1) (t+n+gap i)) =
        (b.read (i+1) t ^^ b.read (i+1) (t+gap i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [←Nat.add_assoc,show t+n+1+gap i=t+n+gap i+1 by omega,b.update _ _ (by omega),
        b.update _ _ (by omega),←eq (t+n) (by omega) (by omega)]
      exact (show ∀ a b c : Bool,((c ^^ a) ^^ (c ^^ b))=(a ^^ b) by decide) _ _ _
        |>.trans (ih (by omega))
  have z := invariant (gap i) (Nat.le_refl _)
  rw [Nat.add_assoc,←double,show gap (i+1)=5*2^(i+1) by rfl,b.flip _ _ l] at z
  exact (show ∀ a b : Bool,(b ^^ !a)≠(a ^^ b) by decide) _ _ z

variable {b : Bank x c} {i t : Nat}

theorem Link.next (g : Link b i t) : Link b i (t+gap i) := by
  refine ⟨Nat.le_trans g.1 (Nat.le_add_right _ _),?_⟩
  rw [Nat.add_assoc,←double,b.same _ _ g.1]
  exact Ne.symm g.2

theorem Link.forever (g : Link b i t) (m : Nat) : Link b i (t+gap i*m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.next

theorem Link.polarity (g : Link b i t) (m : Nat) :
    let u := t+gap i*m
    b.drive (i+1) u=((b.drive (i+1) t ^^ b.read i t) ^^ b.read i u) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    have h := g.forever m
    have z : b.drive (i+1) (t+gap i*m+gap i)=(!b.drive (i+1) (t+gap i*m)) :=
      (show ∀ a b : Bool,a≠b → b=(!a) by decide) _ _ h.2
    have w : b.read i (t+gap i*m+gap i)=(!b.read i (t+gap i*m)) :=
      b.flip i _ (Nat.le_trans (b.ordered (show i<i+1 by omega)).2.2 h.1)
    rw [Nat.mul_succ,←Nat.add_assoc,z,ih,w]
    exact (show ∀ a b : Bool,(!(a ^^ b))=(a ^^ !b) by decide) _ _

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
