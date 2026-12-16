import Rule30.PentaTollSwiftHold

/-! A common source law for denser encodings. Restrict the east
selector to a fixed set containing all possible root addresses.
Every other enabled group uses one raw western lamp. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

theorem divisible : c.period%81=0 := by
  rw [period,show c.window=2+(c.depth+c.depth) by unfold window;omega,Nat.pow_add]
  rw [show 9^2=81 by decide]
  omega

theorem startRoot {w : List α} {g : Nat} (h : c.startBit w g=true) :
    (∃a,∃i,3*g+2=c.period*i+c.root a) ∧ c.fromEast (3*g+2)=true := by
  obtain ⟨i,l,r⟩ := (c.seedBit_iff _ _).mp h
  exact ⟨⟨w[i],_,r⟩,by rw [r];exact c.rootEast _ _⟩

theorem residue {a : α} {g i : Nat} (h : 3*g+2=c.period*i+c.root a) :
    g%27=6 ∧ g/27=c.period/81*i+pack (c.encode a).reverse := by
  have e : c.period*i=81*(c.period/81*i) := by
    rw [←Nat.mul_assoc,show 81*(c.period/81)=c.period by have := c.divisible;omega]
  rw [e] at h
  unfold root at h
  omega

end Rule30.Penta.Toll.Swift.Nine.Code

namespace Rule30.Penta.Toll.Swift.Hold
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

/-- A sample at a new east location is required only where this
schedule can actually ask for it, including low preload cells. -/
def Uses (select : Nat → Bool) (east : Row → Nat → Bool) (x : Row) (g : Nat) :=
  if select g && Nine.fixed.fromEast (3*g+2) then east x g
  else voice x (g-Nine.fixed.period/3)

def Transport (select : Nat → Bool) (east : Row → Nat → Bool) (x : Row) :=
  ∀g,0<g → enabled g → sample x g=Uses select east x g

variable {x : Row} {p : Two.CM.Table} {σ : Two.CM.State}

theorem covered (e : Fits x cards) (select : Nat → Bool) (east : Row → Nat → Bool)
    (covers : ∀g,preload p σ g=true → select g=true)
    (content : ∀g,select g=true → east x g=preload p σ g) (g : Nat) :
    Uses select east x g=(preload p σ g || Nine.fixed.laterBit (voice x) g) := by
  have a (k : Nat) (h : voice x k=true) :
      Nine.fixed.openAt (k/3)=true := ((Bool.and_eq_true _ _).mp (active e k h)).1
  have b := Nine.fixed.laterAt (voice x) (3*g+2)
  rw [show (3*g+2)/3=g by omega] at b
  rw [Uses]
  split
  · rename_i h
    obtain ⟨s,r⟩ := (Bool.and_eq_true _ _).mp h
    have z : Nine.fixed.laterBit (voice x) g=false := by
      apply Bool.eq_false_iff.mpr
      intro q
      rw [b] at q
      rw [Nine.Code.holdWest a q] at r
      contradiction
    rw [z,Bool.or_false,content g s]
  rename_i h
  have z : preload p σ g=false := by
    apply Bool.eq_false_iff.mpr
    intro q
    exact h ((Bool.and_eq_true _ _).mpr ⟨covers _ q,(Nine.fixed.startRoot q).2⟩)
  rw [z,Bool.false_or,Nine.Code.laterBit]
  split
  · rw [Nat.sub_eq_zero_of_le (by omega),zeroLamp e]
  rfl

theorem equipped (e : Fits x cards) {select : Nat → Bool} {east : Row → Nat → Bool}
    (covers : ∀g,preload p σ g=true → select g=true)
    (content : ∀g,select g=true → east x g=preload p σ g)
    (h : Transport select east x) : Returns p σ x := by
  intro g a
  by_cases l : 0<g
  · rw [h _ l a,covered e _ _ covers content]
    rfl
  obtain ⟨r,b,g'⟩ := a
  have z : Nine.fixed.age 0=Nine.fixed.depth+1 := Nine.Code.unmarked [] _
  rw [Nine.Code.openAt,decide_eq_true_eq,show (3*g+r)/9=0 by omega,z] at g'
  omega

end Rule30.Penta.Toll.Swift.Hold
