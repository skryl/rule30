import Rule30.QuickStopApertureRank

/-! A one-site widening uses the actual eastern cell and both edges of
the previous certificate. A path of width w gains one physical bit. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

structure At (g : Graph) (x : Row) (t i : Nat) : Prop where
  lt : i<g.size
  phase : g.phase i=t%11
  bound : g.word i<2^g.width
  bits : Upper (run x t) g.width (g.word i)

def outside (g : Graph) (x : Row) (t : Nat) := run x t (1+↑g.width)

def Path (g : Graph) (x : Row) (l r : Nat) :=
  ∃ f : Nat → Nat,∀ t,l≤t → t+l≤r →
    At g x t (f t) ∧ (t+1+l≤r → g.road (f t) (outside g x t)=f (t+1))

variable {g h : Graph} {p : Lift} {x : Row} {i t l r : Nat}

theorem bit {z n : Nat} (b : Bool) (q : z<2^n) :
    (entry n z b).testBit n=b := by
  have d := Nat.two_pow_pos n
  cases b
  · change z.testBit n=false
    rw [Nat.testBit_to_div_mod,Nat.div_eq_of_lt q]
    decide
  change (z+2^n).testBit n=true
  rw [Nat.testBit_to_div_mod,Nat.add_div_right _ d,Nat.div_eq_of_lt q]
  decide

theorem At.extend (u : At g x t i) :
    Upper (run x t) (g.width+1) (entry g.width (g.word i) (outside g x t)) := by
  obtain ⟨b,m⟩ := Map.extend u.bits u.bound
  have q : outside g x t=b := (m g.width (by omega)).trans (bit b u.bound)
  rw [q]
  exact m

theorem At.pass (u : At g x t i) (c : Checks g h p)
    (a : p.code i (outside g x t)<h.size) :
    At h x t (p.code i (outside g x t)) := by
  obtain ⟨q,v⟩ := (works c u.lt _).2.1 a
  refine ⟨a,q.trans u.phase,?_,?_⟩
  · rw [v,c.1,Nat.pow_succ]
    have := u.bound
    unfold entry
    split <;> omega
  rw [v,c.1]
  exact u.extend

theorem At.next (u : At g x t i) (pos : 0<g.width) (c : Checks g h p) :
    outside g x (t+1)=(g.tip i ^^ (outside g x t || outside h x t)) := by
  have a := u.bits (g.width-1) (by omega)
  rw [outside,run,step,localRule,Graph.tip,←a,outside,outside,c.1]
  congr 3 <;> omega

theorem Path.grow (m : Path g x l r) (pos : 0<g.width) (c : Checks g h p) :
    Path h x (l+p.depth) r := by
  obtain ⟨f,s⟩ := m
  let v (t : Nat) := p.code (f t) (outside g x t)
  have edge (t : Nat) (a : l≤t) (b : t+1+l≤r) :
      (h.size≤v (t+1) → v (t+1)<h.size+p.depth → h.size≤v t ∧ v t<v (t+1)) ∧
      (h.size+p.depth≤v t → h.size+p.depth≤v (t+1) ∧ v (t+1)<v t) ∧
      (v t<h.size → v (t+1)<h.size → h.road (v t) (outside h x t)=v (t+1)) := by
    obtain ⟨u,d⟩ := s t a (by omega)
    have w := (works c u.lt (outside g x t)).2.2
    rw [d b] at w
    have k := w (s _ (by omega) b).1.lt (outside h x t)
    rw [←u.next pos c] at k
    exact k
  have layer : Ranked v h.size p.depth l r := by
    intro t a b
    refine ⟨(works c (s _ a b).1.lt _).1,?_⟩
    intro y
    exact ⟨(edge t a y).1,(edge t a y).2.1⟩
  refine ⟨v,?_⟩
  intro t a b
  have z := interior layer a b
  refine ⟨(s t (by omega) (by omega)).1.pass c z,?_⟩
  intro y
  exact (edge t (by omega) (by omega)).2.2 z (interior layer (by omega) y)

end Rule30.Quick.Stop.Free.Port.Aperture
