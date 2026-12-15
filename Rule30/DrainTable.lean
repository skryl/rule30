import Rule30.DrainLayout

/-! Arithmetic decoder for a single ordinary cyclic tag table. -/
namespace Rule30.Drain.Machine
open CTS (Program)
variable {S A : Type} (m : Machine S A)

def entry (s : S) (b : Bool) (r i : Nat) : Word :=
  if b then
    if i=m.alphabet.count then m.close (m.switch s r)
    else m.carry (m.switch s r) (m.alphabet.name i)
  else
    if i=m.alphabet.count then m.relay s r
    else (m.emit s r (m.alphabet.name i)).flatMap m.normal

def table (n : Nat) : Word :=
  let a := n%m.stride
  let v := a/m.width
  if n+1=m.period then []
  else m.entry (m.states.name (v/2)) (decide (v%2=1)) (n/m.stride) (a%m.width)

def program : Program := ⟨m.period,m.period_pos,fun i => m.table i.val⟩

theorem decompose (k d v : Nat) (h : v<d) :
    (k*d+v)/d=k ∧ (k*d+v)%d=v := by
  have h₀ : 0<d := by omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ h₀,Nat.div_eq_of_lt h,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem bounds (s : S) (b : Bool) {r k : Nat} (a : r<m.modulus)
    (h : k≤m.alphabet.count) : m.site s b r+k+1<m.period := by
  have := m.end_room s b a
  rw [width] at this
  omega

theorem aligned (s : S) (b : Bool) {r k : Nat} (a : r<m.modulus)
    (h : k≤m.alphabet.count) :
    m.table (m.site s b r+k)=m.entry s b r k := by
  have e := m.bounds s b a h
  have f := m.base_room s b
  have u : k<m.width := by unfold width;omega
  obtain ⟨c,d⟩ := decompose r m.stride (m.first s b+k) (by omega)
  obtain ⟨g,j⟩ := decompose (2*m.states.index s+b.toNat) m.width k u
  simp only [table,if_neg (Nat.ne_of_lt e)]
  simp only [site,Nat.add_assoc _ (m.first s b) k,d,c]
  rw [first,g,j]
  suffices (2*m.states.index s+b.toNat)/2=m.states.index s ∧
      decide ((2*m.states.index s+b.toNat)%2=1)=b by
    rw [this.1,this.2,m.states.recover]
  cases b <;> simp <;> omega

theorem rule (s : S) (b : Bool) {r : Nat} (h : r<m.modulus) (a : A) :
    m.table (m.site s b r+m.alphabet.index a)=
      if b then m.carry (m.switch s r) a else (m.emit s r a).flatMap m.normal := by
  have l := m.alphabet.below a
  rw [m.aligned s b h (Nat.le_of_lt l)]
  simp [entry,Nat.ne_of_lt l,m.alphabet.recover]

theorem delimiter (s : S) (b : Bool) {r : Nat} (h : r<m.modulus) :
    m.table (m.site s b r+m.alphabet.count)=
      if b then m.close (m.switch s r) else m.relay s r := by
  rw [m.aligned s b h (Nat.le_refl _)]
  simp [entry]

end Rule30.Drain.Machine
