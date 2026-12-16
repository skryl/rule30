import Rule30.PentaSpliceChimeVerdict

/-! The tag table returns to the same phase each period. If
three of these phase boundaries are reached, two share a
register value. No requested observation horizon is needed. -/
namespace Rule30.Penta.Splice.Signal
open Chime Chime.Source
set_option Elab.async false
variable {u : Source} {d : Bool} {a b i : Nat}

theorem sameCode (u : Source) (a b : Nat) (h : a%u.r=b%u.r) (i : Nat) :
    u.tape.code (a+i)=u.tape.code (b+i) := by
  rw [←u.reduce (a+i),←u.reduce (b+i),
    Nat.add_mod a i u.r,Nat.add_mod b i u.r,h]

theorem sameReg (h : a%u.r=b%u.r)
    (g : u.tape.stateAt d a=u.tape.stateAt d b) (i : Nat) :
    u.tape.stateAt d (a+i)=u.tape.stateAt d (b+i) := by
  induction i with
  | zero => exact g
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,Tape.stateAt,Tape.stateAt,sameCode u a b h i,ih]

theorem sameHit (h : a%u.r=b%u.r)
    (g : u.tape.stateAt d a=u.tape.stateAt d b) (i : Nat) :
    u.ring d (a+i)=u.ring d (b+i) := by
  simp only [Source.ring,Chime.pair,sameCode u a b h i,sameReg h g i]

theorem cycle (u : Source) (d : Bool) :
    ∃a b,a<b ∧ b≤2*u.r ∧ ∀i,u.ring d (a+i)=u.ring d (b+i) := by
  have s := u.loop.1
  by_cases h : u.tape.stateAt d 0=u.tape.stateAt d u.r
  · exact ⟨0,u.r,s,by omega,sameHit (by simp) h⟩
  by_cases g : u.tape.stateAt d 0=u.tape.stateAt d (2*u.r)
  · exact ⟨0,2*u.r,by omega,Nat.le_refl _,sameHit (by simp) g⟩
  refine ⟨u.r,2*u.r,by omega,Nat.le_refl _,sameHit (by simp) ?_⟩
  generalize u.tape.stateAt d 0=x at h g
  cases x <;> cases c : u.tape.stateAt d u.r <;> cases z : u.tape.stateAt d (2*u.r) <;>
    simp_all

theorem closed (h : u.Clear d (2*u.r)) (i : Nat) : u.ring d i=false := by
  obtain ⟨a,b,q,r,e⟩ := cycle u d
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : i<b
    · exact h i (by omega)
    rw [←show b+(i-b)=i by omega,←e]
    exact ih _ (by omega)

theorem bounded (u : Source) (d : Bool) :
    Halts CTS.next CTS.halted (u.start d) ↔ CTS.halted (u.atStep d (2*(2*u.r))) := by
  constructor
  · intro h
    rw [Source.empty]
    obtain ⟨t,g⟩ := (u.empties d).mp h
    have f : Sync (u.movie d) (Chime.pair u.tape d) := normal _ _
    obtain ⟨i,_,v⟩ := (f.sounds _ _).mp g
    by_cases a : ∃j,j<2*u.r ∧ u.ring d j=true
    · exact a
    have q : u.Clear d (2*u.r) := by
      intro j l
      cases w : u.ring d j
      · rfl
      exact False.elim (a ⟨j,l,w⟩)
    change u.ring d i=true at v
    rw [closed q] at v
    contradiction
  exact fun h => ⟨_,h⟩

end Rule30.Penta.Splice.Signal
