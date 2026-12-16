import Rule30.Basic

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

def send (k : Nat) := 69537*k+8
def early (k : Nat) := send k+k%2
def length (k : Nat) := 69538-2*(k%2)
def span (D : Nat) := 69537*D
def due (D N k : Nat) := span D*(N+k)

structure Good (D N : Nat) : Prop where
  size : 2≤D
  even : D%2=0
  delay : 1≤N

theorem advance (k : Nat) : early (k+1)=early k+length k := by
  unfold early send length;omega

theorem next (D N k : Nat) : due D N (k+1)=due D N k+span D := by
  rw [due,due,←Nat.add_assoc,Nat.mul_succ]

theorem large (g : Good D N) : 139074≤span D := by
  have := g.size;unfold span;omega

theorem starts (g : Good D N) : 139074≤due D N 0 :=
  Nat.le_trans (large g) (Nat.le_mul_of_pos_right _ g.delay)


theorem past (g : Good D N) (k : Nat) : early k+1≤due D N k := by
  induction k with
  | zero => have := starts g;unfold early send;omega
  | succ k ih =>
    rw [advance,next]
    have := large g
    unfold length;omega

theorem aligned (g : Good D N) (k : Nat) : due D N k%2=0 := by
  rw [due,span,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_mod,g.even,Nat.zero_mul]

def date (D N k : Nat) := (due D N k+early k)/2
def place (D N k : Nat) := (due D N k-early k)/2

theorem coords (g : Good D N) (k : Nat) :
    date D N k+place D N k=due D N k ∧
    date D N k=place D N k+early k ∧ 0<place D N k := by
  have := past g k
  have := aligned g k
  unfold date place early send at *
  omega


end Rule30.Penta.Mirror
