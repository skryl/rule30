import Rule30.CouplerStripeSelectLatchPacket

/-! On the blank run the control and memory are two literal sites, including when the incoming marker was low. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

variable {x : Row} {i : Int} {n : Nat} {b p : Bool}

theorem Carry.first (h : Carry x i b p) : x i=b := by
  obtain ⟨u,g,_,a,_⟩ := h
  simpa using (g 0 (by decide)).trans a

theorem mirror {v u : Nat} (h : Match x i v 10) (e : Match x i u 5) :
    v%32=u%32 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show 32=2^5 by rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : k<5
  · rw [←e k a,←h k (by omega)]
  rw [decide_eq_false a,Bool.false_and,Bool.false_and]

theorem Carry.known (h : Carry x i b p) : valid (Trail.bits x i) b p := by
  obtain ⟨u,a,l,e,k⟩ := h
  have s := Trail.packedAt x i
  have f := mirror s a
  refine ⟨by omega,?_,?_⟩
  · rw [←s 0 (by decide),a 0 (by decide),e]
  rw [memory,f]
  exact k

theorem identify (h : Carry x (port i n) b p) :
    ∃ z,Gate.arrival x i n=code b p z := by
  let v : Fin 1024 := ⟨Trail.bits x (port i n),Plan.Packed.pack_lt _ _⟩
  have k : valid v.val b p := h.known
  have a := settle v k.1 (11+16*n)
  rw [k.2.1,k.2.2,show 12+4*(11+16*n)=delay n-8 by unfold delay;omega] at a
  rcases a with q|q
  · exact ⟨false,q⟩
  exact ⟨true,q⟩

theorem starter (x : Row) (i : Int) (b p : Bool)
    (a : x i=b) (u : x (i+1)=true)
    (l : x (i+2)=p) (d : x (i+3)=p) (e : x (i+4)=false) :
    Carry x i b p := by
  let v := b.toNat+2+12*p.toNat
  have g (c q : Bool) :
      let k := c.toNat+2+12*q.toNat
      valid k c q ∧ k.testBit 0=c ∧ k.testBit 1=true ∧ k.testBit 2=q ∧
      k.testBit 3=q ∧ k.testBit 4=false := by
    intro k
    unfold valid k
    cases c <;> cases q <;> decide
  obtain ⟨f,s,t,w,y,z⟩ := g b p
  refine ⟨v,?_,f⟩
  intro k j
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with r|r|r|r|r <;> subst k
  · simpa [v] using a.trans s.symm
  · exact u.trans t.symm
  · exact l.trans w.symm
  · exact d.trans y.symm
  exact e.trans z.symm

end Rule30.WriteChain.Select.Latch
