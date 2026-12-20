import Rule30.BobbinLogicReturnSubstRigid

/-! Path-sum rigidity lifts from residues to natural numbers. Equal
residues on every edge permit simultaneous integer division by five,
while retaining equality of the two observed path sums. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def total (a b : Tape) (f : Weight Nat) (p q : Tape) : Word → Nat
  | [] => 0
  | i::w => f p q i+total a b f (act (letter a b i) p) (act (letter a b i) q) w

def Agreement (a b : Tape) (u v : Word) (n m : Nat) (f g : Weight Nat) :=
  ∀p q : Tape,p.length=n → q.length=m →
    total a b f p q u=total a b g p q u ∧ total a b f p q v=total a b g p q v

variable {a b p q : Tape} {u v : Word} {n m : Nat} {f g : Weight Nat}

def residual (f g : Weight Nat) : Weight Digit := fun p q i => phase (f p q i)-phase (g p q i)

private theorem plus (x y : Nat) : phase (x+y)=phase x+phase y := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

theorem reduced (a b : Tape) (f g : Weight Nat) (p q : Tape) (w : Word) :
    flow a b (residual f g) p q w=phase (total a b f p q w)-phase (total a b g p q w) := by
  induction w generalizing p q with
  | nil => rw [flow,total,total];decide
  | cons i w ih =>
    have s (r t x y : Digit) : r-t+(x-y)=r+x-(t+y) := by decide +revert
    rw [flow,total,total,ih,plus,plus,residual,s]

def Mod (n m : Nat) (f g : Weight Nat) :=
  ∀p q : Tape,p.length=n → q.length=m → ∀i,f p q i%5=g p q i%5

theorem Agreement.mod (h : Separates u v) (e : Agreement a b u v n m f g) : Mod n m f g := by
  have z : Zero a b u v n m (residual f g) := by
    intro p q l k
    have j (x : Digit) : x-x=0 := by decide +revert
    rw [reduced,reduced,(e _ _ l k).1,(e _ _ l k).2,j,j]
    exact ⟨rfl,rfl⟩
  intro p q l k i
  have d := rigid h _ _ _ _ _ z p q l k i
  rw [residual] at d
  exact congrArg Fin.val ((show ∀x y : Digit,x-y=0 → x=y by decide) _ _ d)

def divide (f : Weight Nat) : Weight Nat := fun p q i => f p q i/5

theorem divided (a b : Tape) (z : Mod n m f g) (l : p.length=n) (k : q.length=m) (w : Word) :
    total a b f p q w + 5*total a b (divide g) p q w=
      total a b g p q w + 5*total a b (divide f) p q w := by
  induction w generalizing p q with
  | nil => rfl
  | cons i w ih =>
    have d := ih (p:=act (letter a b i) p) (q:=act (letter a b i) q)
      (by rw [Action.length,l]) (by rw [Action.length,k])
    have s := z _ _ l k i
    simp only [total]
    change f p q i+_ + 5*(g p q i/5+_)=g p q i+_ + 5*(f p q i/5+_)
    omega

theorem Agreement.divide (h : Separates u v) (e : Agreement a b u v n m f g) :
    Agreement a b u v n m (divide f) (divide g) := by
  intro p q l k
  obtain ⟨s,t⟩ := e _ _ l k
  have a1 := divided a b (e.mod h) l k u
  have a2 := divided a b (e.mod h) l k v
  constructor <;> omega

theorem equalWeight (h : Separates u v) (e : Agreement a b u v n m f g)
    (l : p.length=n) (k : q.length=m) (i : Bool) : f p q i=g p q i := by
  generalize d : f p q i+g p q i=t
  induction t using Nat.strongRecOn generalizing f g with
  | ind t ih =>
    by_cases z : t=0
    · omega
    have sm : f p q i / 5 + g p q i / 5<t := by omega
    have u := ih _ sm (e.divide h) rfl
    have r := e.mod h p q l k i
    rw [divide,divide] at u
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
