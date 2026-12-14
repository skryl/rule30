import Rule30.QuickLibraryPulseDeck

/-!
The finite prefix checks imply the full transition and both
boundary rays with no bound on the unknown upper word.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck
open Packet Plan.Packed

variable {w n t i : Nat} {b : Bool}

theorem Reg.bit (h : Reg b w) : w.testBit 2=b := by
  have e := congrArg (fun x : Nat => x.testBit 2) h
  have l : 2<13 := by decide
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at e
  rw [e]
  cases b <;> decide

theorem Reg.low (h : Reg b w) :
    ∃ j<16, w%2^(13+4)=tag b+j*2^13 := by
  refine ⟨w%2^(13+4)/2^13,?_⟩
  simp [Reg] at h ⊢
  omega

theorem Card.low (c : Card) (w n : Nat) :
    c.input w % 2^(104+n)=c.input (w%2^n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<104
  · have h (x : Nat) : (c.input x).testBit i=c.code.testBit i := by
      simpa [bit,Card.input] using
        (join_left (L:=1) (x:=c.code) (y:=x) (j:=0) (by decide) a)
    simp [h,Nat.testBit_mod_two_pow,show i<104+n by omega]
  have h (x : Nat) : (c.input x).testBit i=x.testBit (i-104) := by
    simpa [bit,Card.input] using
      (join_right (L:=1) (x:=c.code) (y:=x) (j:=0) (i:=i) (n:=104) (by omega))
  simp [h,Nat.testBit_mod_two_pow,show (i-104<n) ↔ i<104+n by omega]

theorem Reg.initial (h : Reg b w) (c : Card) :
    c.input w % 2^span ∈ c.guess b := by
  obtain ⟨j,l,e⟩ := h.low
  rw [span,Nat.add_assoc,Card.low,e,Card.guess]
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr l,rfl⟩

theorem Reg.track (h : Reg b w) (c : Card) (ht : t≤104) :
    c.check b (sense w) t (Pulse.Trace.view (c.input w) span t)=true := by
  have path : ∀ k≤104, c.pick (sense w) (0+k) (Pulse.Trace.view (c.input w) span k)=true := by
    intro k hk
    rw [Card.pick,Nat.zero_add]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      rw [Pulse.Trace.bit (by decide),sense,beq_self_eq_true]
    rfl
  simpa only [Nat.zero_add] using Trace.sound (h.initial c) (verified c b (sense w)) path ht

theorem Reg.next (h : Reg b w) (c : Card) :
    Reg (c.out b (sense w)) (c.next w) := by
  have a := h.track c (t:=104) (by decide)
  rw [Card.check,if_pos rfl,beq_iff_eq,Pulse.Trace.view,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 13≤span-104))] at a
  exact a

theorem Reg.shield (h : Reg b w) (c : Card) (ht : t<104) :
    ((evolve (c.input w) t).testBit 0,(evolve (c.input w) t).testBit 1)=c.pair t := by
  have a := h.track c (Nat.le_of_lt ht)
  rw [Card.check,if_neg (by omega),Bool.and_eq_true,beq_iff_eq] at a
  have low (i : Nat) (hi : i<2) : (evolve (c.input w) t).testBit i=(c.front t).testBit i := by
    rw [←a.1,show 4=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      Pulse.Trace.bit (by unfold span;omega)]
  rw [Card.pair,low 0 (by decide),low 1 (by decide)]

theorem Reg.face (h : Reg b w) (c : Card) :
    evolve (c.input w) 26%2^87=c.header b (sense w) := by
  have a := h.track c (t:=26) (by decide)
  rw [Card.check,if_neg (by decide),Bool.and_eq_true,if_pos rfl,beq_iff_eq,Pulse.Trace.view,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 87≤span-26))] at a
  exact beq_iff_eq.mp a.2

theorem Reg.early (h : Reg b w) (l r : Bool) :
    let z := evolve ((Card.slot l r).input w) 8
    z.testBit 106=b ∧ z.testBit 88=l ∧ z.testBit 86=r := by
  have a := h.track (.slot l r) (t:=8) (by decide)
  simp only [Card.check,Card.early,if_false,if_true,Bool.and_eq_true,beq_iff_eq,
    show ¬(8=104) by decide,show ¬(8=26) by decide,show ¬(8=91) by decide] at a
  rw [Pulse.Trace.bit (by decide : 106<span-8),Pulse.Trace.bit (by decide : 88<span-8),
    Pulse.Trace.bit (by decide : 86<span-8)] at a
  exact ⟨a.2.1.1,a.2.1.2,a.2.2⟩

theorem Reg.selected (h : Reg b w) (l r : Bool) :
    (evolve ((Card.slot l r).input w) 11).testBit 95=select b l r := by
  have a := h.track (.slot l r) (t:=11) (by decide)
  simp [Card.check,Card.early] at a
  exact (Pulse.Trace.bit (by decide : 95<span-11) _).symm.trans a.2

theorem Reg.inverts (h : Reg b w) (c : Card) :
    (evolve (c.input w) 91).testBit 15=(!c.out b (sense w)) := by
  have a := h.track c (t:=91) (by decide)
  simp [Card.check] at a
  exact (Pulse.Trace.bit (by decide : 15<span-91) _).symm.trans a.2

end Rule30.Quick.Seven.Library.Pulse.Deck
