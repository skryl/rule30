import Rule30.ForwardLoomRigidityTrace

/-! A certificate is a sequence of forbidden prefixes. Each entry
is a direct contradiction, a split into two wider words, or a
reference to the four possible neighboring windows one tick away. -/
namespace Rule30.ForwardLoom.Rigidity
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (hop)

structure Lane where
  k : Nat
  a : Nat
  b : Nat

def phase (s : Nat) := s%128
def width (s : Nat) := s/128%32
def value (s : Nat) := s/4096%2^24

def lower (s : Nat) := s/2^36%64
def upper (s : Nat) := s/2^42

def get (stack i : Nat) := (stack >>> (48*i))%2^48
def push (stack y : Nat) := y%2^48+2^48*stack

theorem newest (stack y : Nat) : get (push stack y) 0=y%2^48 := by
  simp [get,push]

theorem older (stack y i : Nat) : get (push stack y) (i+1)=get stack i := by
  rw [get,get,Nat.mul_add,Nat.mul_one,Nat.add_comm,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (push stack y) 48,push,Nat.add_mul_div_left _ _ (by decide : 0<2^48),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<2^48)),Nat.zero_add]

def ref (stack refs n : Nat) := get stack ((refs >>> (12*n))%4096)

def covers (s l h p m x : Nat) :=
  lower s≤l ∧ upper s≤h ∧
  0<width s ∧ width s≤m ∧ phase s=p ∧ value s=x%2^(width s)

def Lane.possible (r : Lane) (p v : Nat) :=
  localRule (r.a.testBit p) (r.b.testBit p) (v.testBit 0)=r.a.testBit ((p+1)%r.k) ∧
  localRule (r.b.testBit p) (v.testBit 0) (v.testBit 1)=r.b.testBit ((p+1)%r.k)

def Lane.check (r : Lane) (stack : Nat) (s command : Nat) : Prop :=
  let p := phase s
  let m := width s
  let x := value s
  let tag := command%4
  let child := ref stack (command/4)
  if tag=0 then m=2 ∧ 1≤upper s ∧ ¬r.possible p x
  else if tag=1 then ∀ i : Fin 2, covers (child i.val) (lower s) (upper s) p (m+1) (x+2^m*i.val)
  else if tag=2 then 2≤m ∧ 1≤upper s ∧ ∀ i : Fin 4, covers (child i.val) (lower s+1) (upper s-1) ((p+1)%r.k) m
      (hop x%2^(m-2)+2^(m-2)*i.val)
  else 2≤m ∧ 1≤lower s ∧ ∀ i : Fin 4, covers (child i.val) (lower s-1) (upper s+1) ((p+r.k-1)%r.k) m
      (prev (x%2^(m-2)) (m-2) i.val)

instance (s l h p m x : Nat) : Decidable (covers s l h p m x) := by unfold covers;infer_instance

instance (r : Lane) (p v : Nat) : Decidable (r.possible p v) := by unfold Lane.possible;infer_instance

instance (r : Lane) (stack : Nat) (s command : Nat) :
    Decidable (r.check stack s command) := by unfold Lane.check;dsimp;infer_instance

def Align (x : Row) (j : Int) (r : Lane) (d start : Nat) :=
  ∀ t≥start,frame x t (j-2)=r.a.testBit ((d+t)%r.k) ∧
      frame x t (j-1)=r.b.testBit ((d+t)%r.k)

def Window (x : Row) (j : Int) (r : Lane) (d start stop : Nat) :=
  ∀ t≥start, t≤stop → frame x t (j-2)=r.a.testBit ((d+t)%r.k) ∧
      frame x t (j-1)=r.b.testBit ((d+t)%r.k)

structure Trial where
  x : Row
  j : Int
  r : Lane
  d : Nat
  start : Nat
  stop : Nat
  positive : 0<r.k
  seen : Window x j r d start stop

namespace Trial
variable (a : Trial)

def Valid (s : Nat) := ∀ t≥a.start+lower s,t+upper s≤a.stop → (a.d+t)%a.r.k=phase s →
    read a.x a.j t (width s)≠value s

def Good (stack : Nat) := ∀ i, 0<width (get stack i) →
    a.Valid (get stack i)

theorem possible {t : Nat} (h : a.start≤t) (v : t+1≤a.stop) :
    a.r.possible ((a.d+t)%a.r.k) (read a.x a.j t 2) := by
  obtain ⟨f,g⟩ := a.seen t (by omega) (by omega)
  obtain ⟨u,w⟩ := a.seen (t+1) (by omega) (by omega)
  rw [shift,show a.j-2+1=a.j-1 by omega,show a.j-2+2=a.j by omega,f,g] at u
  rw [shift,show a.j-1+1=a.j by omega,show a.j-1+2=a.j+1 by omega,g] at w
  unfold Lane.possible
  rw [Nat.mod_add_mod,Nat.add_assoc,read,Center.word_bit _ _ (show 0<2 by omega),
    Center.word_bit _ _ (show 1<2 by omega)]
  simpa only [Int.natCast_zero,Int.add_zero,Int.natCast_one] using And.intro u w

variable {a : Trial} {stack : Nat}

theorem covered (q : a.Good stack) {refs i l h p m v t : Nat}
    (z : covers (ref stack refs i) l h p m v) (a₀ : a.start+l≤t) (a₁ : t+h≤a.stop) (e : (a.d+t)%a.r.k=p) :
    read a.x a.j t m≠v := by
  intro f
  obtain ⟨le,ri,z⟩ := z
  unfold ref at le ri
  apply q _ z.1 t (by omega) (by omega) (e.trans z.2.2.1.symm)
  exact (crop _ _ _ z.2.1).symm.trans ((congrArg (·%2^(width (ref stack refs i))) f).trans z.2.2.2.symm)

private theorem backphase {k d t : Nat} (h : 0<k) (v : 0<t) :
    (d+(t-1))%k=((d+t)%k+k-1)%k := by
  rw [show (d+t)%k+k-1=(d+t)%k+(k-1) by omega,Nat.mod_add_mod,
    show d+t+(k-1)=d+(t-1)+k by omega,Nat.add_mod_right]

theorem sound (q : a.Good stack) {s command : Nat}
    (z : a.r.check stack s command) : a.Valid s := by
  intro t ht hd e f
  unfold Lane.check at z
  dsimp only at z
  split at z
  · apply z.2.2
    rw [←f,z.1,←e]
    have := z.2.1
    exact a.possible (by omega) (by omega)
  split at z
  · obtain ⟨u,l,o⟩ := Rigidity.split a.x a.j t (width s) 1
    exact covered q (z ⟨u,l⟩) ht hd e (by rw [o,f])
  have g : width s-2+2=width s := by
    split at z <;> have := z.1 <;> omega
  split at z
  · obtain ⟨u,l,o⟩ := Rigidity.split a.x a.j (t+1) (width s-2) 2
    rw [g,later _ _ _ (width s-2),g,f] at o
    have := z.2.1
    exact covered q (z.2.2 ⟨u,l⟩) (by omega : a.start+(lower s+1)≤t+1) (by omega)
      (by rw [←e,Nat.mod_add_mod,Nat.add_assoc]) o
  have := z.2.1
  let u := read a.x a.j (t-1) (width s)/2^(width s-2)
  have l : u<2^2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm,←Nat.pow_add,g]
    exact small ..
  have p := earlier a.x a.j (t-1) (width s-2)
  rw [g,show t-1+1=t by omega,←crop _ _ _ (show width s-2≤width s by omega),f] at p
  exact covered q (z.2.2 ⟨u,l⟩) (by omega : a.start+(lower s-1)≤t-1) (by omega)
    (by rw [←e,backphase a.positive (by omega)]) p.symm

end Trial
end Rule30.ForwardLoom.Rigidity
