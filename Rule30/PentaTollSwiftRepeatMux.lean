import Rule30.PentaTollSwiftRepeat

/-! No OR gate is needed at an assignment. A single periodic
choice, independent of input length, selects the eastern sample or
the held bit. All held bits have three consecutive destinations. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {α : Type} (c : Code α)

def fromEast (j : Nat) := decide (c.depth<c.age (j/81))

theorem fromEastPeriod (j i : Nat) : c.fromEast (j+c.period*i)=c.fromEast j := by
  have a := ((Local.distanceLocal (c.depth+1)).skip 2).extend
    (show c.depth+1+2≤c.window by have := c.positive;unfold window;omega) j i
  have b : c.age ((j+c.period*i)/81)=c.age (j/81) := a
  rw [fromEast,fromEast,b]

theorem rootEast (a : α) (i : Nat) : c.fromEast (c.period*i+c.root a)=true := by
  rw [Nat.add_comm,c.fromEastPeriod,fromEast,decide_eq_true_eq,age,
    show c.root a/81=pack (c.encode a).reverse by unfold root;omega,unmarked]
  omega

def mux (u v : Nat → Bool) (j : Nat) :=
  if c.fromEast j then u j else hold c.period v j

variable {c} {v : Nat → Bool}

theorem holdWest (active : ∀k,v k=true → c.openAt (k/3)=true)
    {j : Nat} (h : hold c.period v j=true) : c.fromEast j=false := by
  obtain ⟨k,r,l,b,rfl⟩ := (hold_iff _ _ _).mp h
  have a := active k b
  rw [openAt,decide_eq_true_eq] at a
  have g := c.fromEastPeriod (3*k+r) 1
  rw [Nat.mul_one] at g
  rw [show c.period+3*k+r=3*k+r+c.period by omega,g,fromEast,
    show (3*k+r)/81=k/3/9 by omega,decide_eq_false_iff_not]
  exact Nat.not_lt_of_le a.1

theorem single (w : List α) (active : ∀k,v k=true → c.openAt (k/3)=true) (j : Nat) :
    c.mux (c.seedBit w) v j=(c.seedBit w j || hold c.period v j) := by
  rw [mux]
  split
  · rename_i e
    have a : hold c.period v j=false := by
      apply Bool.eq_false_iff.mpr
      intro b
      rw [holdWest active b] at e
      contradiction
    rw [a,Bool.or_false]
  rename_i e
  have a : c.seedBit w j=false := by
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨i,l,rfl⟩ := (c.seedBit_iff _ _).mp b
    exact e (c.rootEast _ _)
  rw [a,Bool.false_or]

theorem muxLine (w : List α) (active : ∀k,v k=true →
    c.filter (c.mux (c.seedBit w) v) (k/3)=true) :
    c.Line w (c.filter (c.mux (c.seedBit w) v)) v := by
  have z : ∀k,v k=true → c.openAt (k/3)=true :=
    fun k h => ((Bool.and_eq_true _ _).mp (active k h)).1
  have e : c.Echo w (c.mux (c.seedBit w) v) v := fun j _ => single w z j
  exact e.line active

end Rule30.Penta.Toll.Swift.Nine.Code
