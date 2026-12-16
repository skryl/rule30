import Rule30.PentaTollSwiftBootSparseCone

/-! The full held two-counter interpreter with an arbitrary periodic
eastern background. For a fixed budget, a separate bounded test at
each finite horizon is equivalent to one finite patch satisfying
the physical return condition on the unassisted infinite orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def install (e : Period) (s : List Nat) := (Hold.stock e).row (Sparse.patch e s)
def radius (n : Nat) := 417222*n+221

theorem right (e : Period) (s : List Nat) (i : Nat) :
    install e s (8+↑i)=(e.read i ^^ decide (i∈s)) := by
  rw [install,Hold.stock,Hold.eastBit,Sparse.bit]

theorem agree (e : Period) (u v : List Nat) (r : Nat) (h : ∀i,i<r → (i∈u ↔ i∈v)) :
    ∀i : Int,i<8+↑r → install e u i=install e v i := by
  intro i l
  by_cases a : i<8
  · rw [install,install,Hold.stock,Hold.input,Eye.appendInput_left _ _ _ _ (by rw [Hold.edge];exact a),
      Eye.appendInput_left _ _ _ _ (by rw [Hold.edge];exact a)]
  rw [show i=8+↑(i-8).toNat by omega,right,right,decide_eq_decide.mpr (h _ (by omega))]

theorem signals (e : Period) (n g : Nat) (l : g<n) (u v : List Nat)
    (h : ∀i,i<radius n → (i∈u ↔ i∈v)) :
    Hold.sample (install e u) g=Hold.sample (install e v) g ∧
    Nine.fixed.laterBit (voice (install e u)) g=Nine.fixed.laterBit (voice (install e v)) g := by
  have r := upper (agree e u v _ h)
  constructor
  · rw [Hold.sample,Hold.sample]
    split
    · rfl
    exact r _ _ (by unfold radius;omega)
  rw [Nine.Code.laterBit,Nine.Code.laterBit]
  split
  · rfl
  rw [voice,voice]
  apply r
  unfold radius length offset
  split
  · omega
  split <;> omega

variable (p : Two.CM.Table) (σ : Two.CM.State) (e : Period)

def check (s : List Nat) (n : Nat) :=
  let x := install e s
  let w := Triad.beginAt (Triad.instanceFor p σ)
  ∀g,g<n → (∃r,r<3 ∧ Nine.fixed.openAt (3*g+r)=true) →
    Hold.sample x g=(Nine.fixed.startBit w g || Nine.fixed.laterBit (voice x) g)

theorem down : Down (check p σ e) :=
  fun _ _ _ l h g t=>h g (by omega)

theorem localTest : Scope (check p σ e) radius := by
  intro n u v h
  constructor <;> intro a g k z
  · obtain ⟨s,t⟩ := signals e n g k u v h
    rw [←s,←t];exact a g k z
  obtain ⟨s,t⟩ := signals e n g k u v h
  rw [s,t];exact a g k z

theorem all (s : List Nat) : (∀n,check p σ e s n) ↔ Hold.Returns p σ (install e s) :=
  ⟨fun h g=>h (g+1) g (by omega),fun h _ g _=>h g⟩

theorem criterion (b : Nat) :
    (∀n,Finite (check p σ e) radius b n) ↔
    ∃s : List Nat,s.length≤b ∧ Hold.Returns p σ (install e s) := by
  rw [(localTest p σ e).one (down p σ e)]
  exact ⟨fun ⟨s,l,h⟩=>⟨s,l,(all p σ e s).mp h⟩,fun ⟨s,l,h⟩=>⟨s,l,(all p σ e s).mpr h⟩⟩

theorem station (b : Nat) (h : ∀n,Finite (check p σ e) radius b n) :
    ∃s : List Nat,s.length≤b ∧
      let y := install e s
      (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
      (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
      ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  obtain ⟨s,l,g⟩ := (criterion p σ e b).mp h
  exact ⟨s,l,Hold.stationary e (Sparse.patch e s) g⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
