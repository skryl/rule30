import Rule30.DrainFirst

/-! Copy sweep. The residue is fixed until the last token.
Only the stop branch erases every letter and leaves the drain word. -/
namespace Rule30.Drain.Machine
variable {S A : Type} (m : Machine S A)

theorem copy (s : S) {r : Nat} (h : r<m.modulus) (a : A) :
    m.Sends (m.site s true r) (m.normal a) (m.site s true r)
      (m.carry (m.switch s r) a) := by
  have b := m.alphabet.below a
  have w := m.room
  rw [width] at w
  have e := m.send _ m.period (m.alphabet.index a)
    (by omega) (m.bounds s true h (Nat.le_of_lt b))
  rw [m.rule s true h] at e
  exact e.land (Nat.add_mod_right ..)

theorem copies (s : S) {r : Nat} (h : r<m.modulus) (v : List A) :
    m.Sends (m.site s true r) (v.flatMap m.normal) (m.site s true r)
      (v.flatMap (m.carry (m.switch s r))) := by
  induction v with
  | nil => exact Sends.nil m _
  | cons a v ih => exact (m.copy s h a).seq ih

theorem transfer (s : S) {r : Nat} (h : r<m.modulus) :
    m.Sends (m.site s true r) (m.relay s r) (m.dest (m.switch s r))
      (m.close (m.switch s r)) := by
  have a := m.end_room s true h
  have b := m.bridge_room s h
  have w := m.room
  rw [width] at w
  have e := m.send _ (m.bridge s r) m.alphabet.count
    (by omega) (m.bounds s true h (Nat.le_refl _))
  rw [m.delimiter s true h] at e
  refine e.land ?_
  rw [bridge,Nat.add_sub_of_le (by omega),Nat.add_comm (2*m.period),Nat.add_mul_mod_self_right]

def result (o : Option S) (v : List A) :=
  v.flatMap (m.carry o)++m.close o

theorem second_pass (s : S) {r : Nat} (h : r<m.modulus) (v : List A) :
    m.Sends (m.site s true r) (m.middle s r v)
      (m.dest (m.switch s r)) (m.result (m.switch s r) v) :=
  (m.copies s h v).seq (m.transfer s h)

theorem result_data (u : S) (v : List A) :
    m.result (some u) v=m.encode u v := rfl

theorem result_last (v : List A) : m.result none v=m.last := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    unfold result at *
    rw [List.flatMap_cons,carry,List.nil_append,ih]

def input (s : S) (v : List A) := m.place (m.site s false 0) (m.encode s v)
def exitWord := m.place 0 m.last

theorem batch (s : S) (v : List A) :
    ∃ n>0, Safe (m.input s v)
      (m.place (m.dest (m.choose s v)) (m.result (m.choose s v) (m.out s 0 v))) n := by
  have f := (m.first_pass s v).all
  have g := (m.second_pass s (Nat.mod_lt (m.mass s v) m.positive) (m.out s 0 v)).all
  refine ⟨_,?_,f.then g⟩
  have h : m.alphabet.count<m.width := by unfold width;omega
  rw [encode,List.length_append,finish,hot_length _ _ h]
  omega

end Rule30.Drain.Machine
