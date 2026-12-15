import Rule30.DrainPath

/-! Active sweep. All data before the end delimiter are read with
the running phase and write a normalized stream of equal-size blocks. -/
namespace Rule30.Drain.Machine
variable {S A : Type} (m : Machine S A)

def pos (s : S) (r : Nat) := m.site s false (r%m.modulus)

theorem pos_mod (s : S) (r : Nat) : m.pos s r=m.site s false r%m.period :=
  (m.location s false r).symm

theorem advance (s : S) (r : Nat) (a : A) :
    (m.pos s r+m.span s a)%m.period=m.pos s (r+m.weight s a)%m.period := by
  rw [pos_mod,pos_mod,Nat.mod_add_mod,Nat.mod_mod,span,
    Nat.add_comm m.period,←Nat.add_assoc,Nat.add_mod_right]
  have e : m.site s false r+m.weight s a*m.stride=m.site s false (r+m.weight s a) := by
    simp only [site,Nat.add_mul]
    omega
  rw [e]

theorem letter (s : S) (r : Nat) (a : A) :
    m.Sends (m.pos s r) (m.active s a) (m.pos s (r+m.weight s a))
      ((m.emit s (r%m.modulus) a).flatMap m.normal) := by
  have b := m.alphabet.below a
  have w := m.room
  have l : m.alphabet.index a+1<m.span s a := by
    unfold span
    rw [width] at w
    omega
  have h := (m.send _ _ _ l
    (m.bounds s false (Nat.mod_lt r m.positive) (Nat.le_of_lt b))).land (m.advance s r a)
  rw [m.rule s false (Nat.mod_lt r m.positive)] at h
  exact h

theorem data (s : S) (r : Nat) (v : List A) :
    m.Sends (m.pos s r) (v.flatMap (m.active s))
      (m.pos s (r+m.mass s v)) ((m.out s r v).flatMap m.normal) := by
  induction v generalizing r with
  | nil => exact Sends.nil m _
  | cons a v ih =>
    rw [List.flatMap_cons,mass,out,List.flatMap_append,←Nat.add_assoc]
    exact (m.letter s r a).seq (ih _)

theorem border (s : S) {r : Nat} (h : r<m.modulus) :
    m.Sends (m.site s false r) m.finish (m.site s true r) (m.relay s r) := by
  have a := m.send _ m.width m.alphabet.count (by unfold width;omega)
    (m.bounds s false h (Nat.le_refl _))
  rw [next_column,delimiter _ _ _ h] at a
  exact a

def encode (s : S) (v : List A) := v.flatMap (m.active s)++m.finish
def middle (s : S) (r : Nat) (v : List A) := v.flatMap m.normal++m.relay s r

theorem first_pass (s : S) (v : List A) :
    let r := m.mass s v%m.modulus
    m.Sends (m.site s false 0) (m.encode s v)
      (m.site s true r) (m.middle s r (m.out s 0 v)) := by
  have h := m.data s 0 v
  rw [Nat.zero_add,pos,pos,Nat.zero_mod] at h
  exact h.seq (m.border s (Nat.mod_lt _ m.positive))

end Rule30.Drain.Machine
