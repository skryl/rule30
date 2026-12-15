import Rule30.DrainSweep

/-!
The two sweeps use distinct columns of the cyclic program. A normal
letter and the delimiter each have one bit set. Their lengths select
the next residue. Unused columns protect the final stop instruction.
-/
namespace Rule30.Drain

def blank (n : Nat) := List.replicate n false
def hot (n j : Nat) := blank j ++ true::blank (n-(j+1))

theorem hot_length (n j : Nat) (h : j<n) : (hot n j).length=n := by
  simp [hot,blank]
  omega

namespace Machine
variable {S A : Type} (m : Machine S A)

def width := m.alphabet.count+2
def stride := 2*m.states.count*m.width+1
def period := m.modulus*m.stride

def first (s : S) (copy : Bool) := (2*m.states.index s+copy.toNat)*m.width
def site (s : S) (copy : Bool) (r : Nat) := r*m.stride+m.first s copy

theorem width_pos : 0<m.width := by unfold width;omega
theorem stride_pos : 0<m.stride := by unfold stride;omega

theorem base_room (s : S) (b : Bool) :
    m.first s b+m.width<m.stride := by
  have h := m.states.below s
  have k : 2*m.states.index s+b.toNat+1≤2*m.states.count := by cases b <;> simp <;> omega
  rw [first,stride,←Nat.succ_mul]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ k)

theorem end_room (s : S) (b : Bool) {r : Nat} (h : r<m.modulus) :
    m.site s b r+m.width<m.period := by
  have v := Nat.mul_le_mul_right m.stride (show r+1≤m.modulus from h)
  rw [Nat.succ_mul] at v
  have := m.base_room s b
  unfold period site
  omega

theorem room : m.width<m.period := by
  have := m.end_room (m.states.name 0) false m.positive
  omega

theorem period_pos : 0<m.period := Nat.lt_trans m.width_pos m.room

theorem location (s : S) (b : Bool) (r : Nat) :
    m.site s b r%m.period=m.site s b (r%m.modulus) := by
  have h : m.site s b (r%m.modulus)<m.period := by
    have := m.end_room s b (Nat.mod_lt r m.positive)
    omega
  rw [site,period,←Nat.mod_add_mod,Nat.mul_mod_mul_right]
  exact Nat.mod_eq_of_lt h

theorem next_column (s : S) (r : Nat) :
    m.site s false r+m.width=m.site s true r := by
  change r*m.stride+(2*m.states.index s+0)*m.width+m.width=
    r*m.stride+(2*m.states.index s+1)*m.width
  rw [Nat.add_zero,Nat.succ_mul (2*m.states.index s) m.width,Nat.add_assoc]

def span (s : S) (a : A) := m.period+m.weight s a*m.stride

def active (s : S) (a : A) := hot (m.span s a) (m.alphabet.index a)
def normal (a : A) := hot m.period (m.alphabet.index a)
def finish := hot m.width m.alphabet.count

def dest : Option S → Nat
  | some u => m.site u false 0
  | none => 0

def bridge (s : S) (r : Nat) :=
  2*m.period+m.dest (m.switch s r)-m.site s true r

def relay (s : S) (r : Nat) := hot (m.bridge s r) m.alphabet.count

theorem bridge_room (s : S) {r : Nat} (h : r<m.modulus) :
    m.period<m.bridge s r := by
  have := m.end_room s true h
  unfold bridge
  omega

/-- The only programmed high bit without a trailing zero. -/
def last := blank (m.period-1)++[true]

def carry (o : Option S) (a : A) : Word :=
  match o with
  | some u => m.active u a
  | none => []

def close (o : Option S) : Word :=
  match o with
  | some _ => m.finish
  | none => m.last

end Machine
end Rule30.Drain
