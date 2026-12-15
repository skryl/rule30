import Rule30.CompassQueueFlareGrowthPacket

/-! If both packet types occur at an even phase, the source must
eventually mark. Starting each new pass at one particular B packet,
an indefinitely quiet trajectory would have to multiply the positive
number of A packets by 3/2 at every pass, staying integral forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)

def count : Word → Nat
  | [] => 0
  | a::v => a.toNat+count v

def parity (r : Bool) : Word → Bool
  | [] => r
  | a::v => parity (r ^^ a) v

def children (r : Bool) : Word → Word
  | [] => []
  | a::v => spawn r a++children (r ^^ a) v

theorem positive (v : Word) : 0<count v ↔ true∈v := by
  induction v with
  | nil => simp [count]
  | cons a v ih =>
    cases a <;> simp [count,Bool.toNat,ih] <;> omega

theorem sum (v w : Word) : count (v++w)=count v+count w := by
  induction v with
  | nil => simp [count]
  | cons a v ih => rw [List.cons_append,count,count,ih,Nat.add_assoc]

theorem rotate (r : Bool) (v w : Word) (h : Even r (v++w)) :
    Even (parity r v) (w++children r v) := by
  induction v generalizing r w with
  | nil => simpa [parity,children] using h
  | cons a v ih =>
    rw [List.cons_append,consume,List.append_assoc] at h
    rw [parity,children,←List.append_assoc]
    exact ih _ _ h.2

theorem offspring (r a : Bool) :
    2*count (spawn r a)+r.toNat=3*a.toNat+(r ^^ a).toNat := by
  cases r <;> cases a <;> decide

theorem ratio (r : Bool) (v : Word) :
    2*count (children r v)+r.toNat=3*count v+(parity r v).toNat := by
  induction v generalizing r with
  | nil => simp [count,children,parity]
  | cons a v ih =>
    rw [children,sum,count,parity]
    have u := offspring r a
    have z := ih (r ^^ a)
    omega

theorem cancel (k n : Nat) (h : 2^k∣3*n) : 2^k∣n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨t,e⟩ := h
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    obtain ⟨s,rfl⟩ : ∃ s,n=2*s := ⟨n/2,by omega⟩
    obtain ⟨v,f⟩ := ih s ⟨t,by omega⟩
    exact ⟨v,by rw [Nat.pow_succ',Nat.mul_assoc,f]⟩

theorem forced (k : Nat) (v : Word) (h : Even false (false::v)) : 2^k∣count (false::v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have g := rotate false (false::v) [] (by simpa)
    rw [List.nil_append] at g
    have f := ratio false (false::v)
    have s : children false (false::v)=false::children false v := rfl
    rw [s] at g
    have p : parity false (false::v)=false := by
      have z := ((consume ..).mp g).1
      exact z.resolve_right (by decide)
    rw [p] at g
    rw [p,s] at f
    obtain ⟨j,e⟩ := ih _ g
    apply cancel
    exact ⟨j,by rw [Nat.pow_succ',Nat.mul_assoc,←e];omega⟩

theorem anchor (r : Bool) (v : Word) (h : Even r (false::v)) :
    r=false ∧ true∉false::v := by
  have a := ((consume ..).mp h).1.resolve_right (by decide)
  subst r
  refine ⟨rfl,?_⟩
  intro g
  have p := (positive _).mpr g
  exact Nat.not_lt_of_ge (Nat.le_of_dvd p (forced (count (false::v)) v h))
    Nat.lt_two_pow_self

theorem mixed (r : Bool) (u v : Word) (h : Even r (u++v)) (b : false∈u) :
    true∉u++v := by
  induction u generalizing r v with
  | nil => simp at b
  | cons a u ih =>
    rw [List.cons_append] at h ⊢
    cases a
    · exact (anchor _ _ h).2
    rw [consume,List.append_assoc] at h
    have z := ih _ _ h.2 (by simpa using b)
    exact False.elim (z (by cases r <;> simp [spawn]))

theorem evenTest (r : Bool) (v : Word) :
    Even r v ↔ false∉v ∨ (r=false ∧ true∉v) := by
  constructor
  · intro h
    by_cases e : false∈v
    · have g : true∉v := by simpa using mixed r v [] (by simpa) e
      right
      refine ⟨?_,g⟩
      cases v with
      | nil => simp at e
      | cons a v =>
        cases a
        · exact (anchor _ _ h).1
        exact False.elim (g (by simp))
    exact .inl e
  rintro (e|⟨rfl,g⟩)
  · exact pureA r v e
  exact pureB _ g

theorem noA (r : Bool) (u v : Word) (g : Odd r (u++v)) : true∉u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append,skip,List.append_assoc] at g
    have z := ih _ g.2
    simp [g.1,z]

theorem oddTest (r : Bool) (v : Word) :
    Odd r v ↔ true∉v ∧ (r=false ∨ false∉v) := by
  constructor
  · intro h
    refine ⟨noA r v [] (by simpa),?_⟩
    cases r
    · exact .inl rfl
    right
    cases v with
    | nil => simp
    | cons a v =>
      have g := ((skip ..).mp h).2
      have z := noA true (v++[true]) [] (by simpa using g)
      exact False.elim (z (by simp))
  rintro ⟨a,b⟩
  induction v with
  | nil => exact vacant _
  | cons t v ih =>
    cases t
    · have f := b.resolve_right (by simp)
      subst r
      rw [skip]
      exact ⟨rfl,by simpa using ih (by simpa using a) (.inl rfl)⟩
    exact False.elim (a (by simp))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
