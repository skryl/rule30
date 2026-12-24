import Rule30.CouplerStripeSelectRearmStation

/-! One setting reports the finite program's final bit with no
external clock. The other repeatedly chooses alternating records,
forwarding the selected new bit into each following choice. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def hit (x : Row) (t : Nat) := Match (Rule30.run x t) (-20-↑t) 0x17a5da 21

theorem inspect (x : Row) (t : Nat) :
    hit x t ↔ mark (ray x t) 0 false ∧ ray x t 0=true := by
  have a (k : Fin 20) : Nat.testBit 0x17a5da k.val=(tag false).testBit k.val := by
    decide +revert +kernel
  constructor
  · intro h
    constructor
    · intro k u
      rw [ray,show 0-20+↑k-↑t= -20-↑t+↑k by omega,h k (by omega)]
      exact a ⟨k,u⟩
    rw [ray,show (0:Int)-↑t= -20-↑t+↑(20:Nat) by omega,h 20 (by decide)]
    decide
  rintro ⟨g,d⟩ k u
  by_cases l : k<20
  · rw [show -20-↑t+↑k=0-20+↑k-↑t by omega]
    exact (g k l).trans (a ⟨k,l⟩).symm
  rw [show k=20 by omega,show -20-↑t+↑(20:Nat)=0-↑t by omega]
  exact d

theorem report (rs : List Record) (b : Bool) (t : Nat) :
    hit (seed false rs b) t ↔
      time rs≤t ∧ (t-time rs)%6=0 ∧ follow rs b=true := by
  have a (l : time rs≤t) (u : (t-time rs)%6=0) :
      ray (seed false rs b) t 0=follow rs b := by
    have e := (repeatAt false rs b ((t-time rs)/6)).control.1
    rw [unchanged,show time rs+6*((t-time rs)/6)=t by omega] at e
    exact e
  rw [inspect,schedule]
  constructor
  · rintro ⟨⟨l,u⟩,v⟩
    exact ⟨l,u,(a l u).symm.trans v⟩
  rintro ⟨l,u,v⟩
  exact ⟨⟨l,u⟩,(a l u).trans v⟩

theorem ever (rs : List Record) (b : Bool) :
    (∃t, hit (seed false rs b) t) ↔ follow rs b=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((report rs b t).mp h).2.2
  intro h
  exact ⟨time rs,(report _ _ _).mpr ⟨Nat.le_refl _,by omega,h⟩⟩

theorem loop (rs : List Record) (b : Bool) (k : Nat) :
    let x := seed true rs b
    let t := time rs+6*k
    let c := ray x t 0
    let y := ray x (t+6)
    (y 2 ^^ ray x t (-10))=c ∧
    (y 6 ^^ ray x t (-6))=(!c) ∧
    Command y 0 (!c) ∧ y 0=y (if c then 2 else 6) := by
  dsimp only
  have h := repeatAt true rs b k
  have d := h.again.control
  rw [Bool.xor_true] at d
  rw [Carrier.add _ (time rs+6*k) 6,h.control.1,h.memory.1,h.memory.2]
  have p := h.answers.1
  have q := h.answers.2.2.2.2
  rw [Int.zero_add] at p q
  refine ⟨?_,?_,d,?_⟩
  · rw [p,Bool.xor_true,Bool.not_not]
  · rw [q,Bool.xor_false]
  rw [d.1]
  split <;> first | exact p.symm | exact q.symm

theorem oscillates (rs : List Record) (b : Bool) (k : Nat) :
    let x := seed true rs b
    ray x (time rs+12*k) 0=follow rs b ∧
    ray x (time rs+12*k+6) 0=(!follow rs b) := by
  have h := (repeatAt true rs b (2*k)).control.1
  have g := (repeatAt true rs b (2*k+1)).control.1
  rw [(alternating _ k).1,show 6*(2*k)=12*k by omega] at h
  rw [(alternating _ k).2,show time rs+6*(2*k+1)=time rs+12*k+6 by omega] at g
  exact ⟨h,g⟩

end Rule30.WriteChain.Select.Rearm
