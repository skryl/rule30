import Rule30.PentaTollSwiftHoldSource

/-! The initial alphabet is much smaller than the interpreter
alphabet. There are eleven possible X symbols at the common
entry and exactly five Y positions, since Y starts at zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Literal
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

abbrev Token := Triad.Token (Fin Universal.size)
def options : List Token :=
  Triad.encoded (Counter.cells.map (.current Universal.entry false) ++
    Counter.block (.current Universal.entry true) 0)

theorem width : options.length=16 := rfl

theorem subset (n : Nat) (a : Token) (h : a∈Triad.beginAt (Fixed.start n)) : a∈options := by
  obtain ⟨u,b,rfl⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  refine ⟨u,?_,rfl⟩
  rcases List.mem_append.mp b with l|r
  · obtain ⟨c,rfl⟩ := Triad.inBlock (.current Universal.entry false) n u l
    have m : c∈Counter.cells := by
      cases c with
      | value r d => cases r <;> cases d <;> decide
      | _ => decide
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c,m,rfl⟩)
  exact List.mem_append_right _ r

def token (g : Nat) := Nine.fixed.address (3*g+2)
def epoch (g : Nat) := (3*g+2)/Nine.fixed.period
def rank (a : Token) := options.idxOf a
def point (g : Nat) := 16*epoch g+rank (token g)
def select (g : Nat) := decide (token g∈options ∧
  (3*g+2)%Nine.fixed.period=Nine.fixed.root (token g))

theorem small {a : Token} (h : a∈options) : rank a<16 :=
  width ▸ List.idxOf_lt_length h

theorem exactRank {a b : Token} (ha : a∈options) (hb : b∈options) (e : rank a=rank b) : a=b := by
  have z := Penta.index ha
  unfold rank at e
  rw [e,Penta.index hb] at z
  exact (Option.some.inj z).symm

theorem chosen {g i : Nat} {a : Token} (h : a∈options)
    (e : 3*g+2=Nine.fixed.period*i+Nine.fixed.root a) :
    select g=true ∧ token g=a ∧ epoch g=i := by
  have r : token g=a := by rw [token,e,(Nine.fixed.fromRoot a i).2]
  have b := (Nine.fixed.rootRange a).2
  refine ⟨?_,r,?_⟩
  · rw [select,decide_eq_true_eq,r,e,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
    exact ⟨h,rfl⟩
  rw [epoch,e,Nat.add_comm,Nat.add_mul_div_left _ _ Nine.fixed.pos,
    Nat.div_eq_of_lt b,Nat.zero_add]

theorem location {g : Nat} (h : select g=true) :
    token g∈options ∧ 3*g+2=Nine.fixed.period*epoch g+Nine.fixed.root (token g) := by
  rw [select,decide_eq_true_eq] at h
  exact ⟨h.1,by rw [←h.2,epoch,Nat.div_add_mod]⟩

theorem advances (g : Nat) :
    select (g+Nine.fixed.period/3)=select g ∧ point (g+Nine.fixed.period/3)=point g+16 := by
  have z : 3*(g+Nine.fixed.period/3)+2=3*g+2+Nine.fixed.period*1 := by
    have := Nine.fixed.aligned
    omega
  have t : token (g+Nine.fixed.period/3)=token g := by rw [token,token,z,Nine.fixed.sameAddress]
  rw [select,select,t,z,Nat.add_mul_mod_self_left,point,point,t,epoch,epoch,z,
    Nat.add_mul_div_left _ _ Nine.fixed.pos]
  exact ⟨rfl,by omega⟩

end Rule30.Penta.Toll.Swift.Hold.Literal
