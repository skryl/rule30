import Rule30.Period20MemoryRipple

/-! On the long program, the marker presents both live counter bits unchanged. The next Rule 30 update of their western neighbor tests whether this value is zero. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

/-- The low three sites of the extended sweep at the marker are the
high count bit, low count bit, and complemented logical control. -/
theorem tapsAtTwenty : ∀b y z : Bool,
    let w := sweep (1+width 1) (2^1*loadedWord true b true y+z.toNat%2^1) 20
    w.testBit 0=z ∧ w.testBit 1=y ∧ w.testBit 2=(!b) := by decide +kernel

variable {x : Row} {b : Bool}

theorem Loaded.reveal (h : Loaded x b true true.toNat) :
    frame x 20 17=x 17 ∧ frame x 20 18=x 18 ∧ frame x 20 19=(!b) := by
  have a := h.cover (h.pack.prepend (oneCell x)) 20
  have q := tapsAtTwenty b (x 18) (x 17)
  exact ⟨(a 0 (by decide : 0<1+width 1)).trans q.1,(a 1 (by decide : 1<1+width 1)).trans q.2.1,
    (a 2 (by decide : 2<1+width 1)).trans q.2.2⟩

theorem Loaded.report (h : Loaded x false true true.toNat) (n : Nat) :
    let t := visit true n+20
    marked true (frame x t) ∧
    count (frame x t)=(count x+3*n)%4 := by
  have e := (h.visits n).1.reveal
  refine ⟨(h.emits n).2 rfl,?_⟩
  dsimp only
  rw [←h.down n,Ruler.add,count,e.1,e.2.1]
  rfl

theorem held (x : Row) (t : Nat) :
    frame x (t+1) 16=frame x t 16 ↔ count (frame x t)=0 := by
  rw [evolve,count]
  change (_ ^^ (frame x t 17 || frame x t 18))=_ ↔ _
  cases frame x t 16 <;> cases frame x t 17 <;> cases frame x t 18 <;> decide

/-- At a marker, the physical test is enabled precisely on a multiple of four
steps from the initial count. No tick beyond a fixed bound is excluded. -/
theorem Loaded.zero (h : Loaded x false true true.toNat) (t : Nat) :
    (marked true (frame x t) ∧ frame x (t+1) 16=frame x t 16) ↔
    ∃n,t=visit true n+20 ∧ n%4=count x := by
  have e : count x<4 := by
    unfold count
    cases x 17 <;> cases x 18 <;> decide
  rw [held]
  constructor
  · rintro ⟨p,q⟩
    have s := ((h.beacon t).1 p).2
    have a : t=visit true (t/spacing true)+20 := by
      rw [visit,Nat.mul_comm]
      have u := Nat.div_add_mod t (spacing true)
      rw [s] at u
      exact u.symm
    refine ⟨_,a,?_⟩
    have u := (h.report (t/spacing true)).2
    rw [←a,q] at u
    omega
  rintro ⟨n,rfl,q⟩
  have u := h.report n
  exact ⟨u.1,u.2.trans (by omega)⟩

end Rule30.Period20.Memory
