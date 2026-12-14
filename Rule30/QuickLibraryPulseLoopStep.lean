import Rule30.QuickLibraryPulseLoop

/-!
The finite prefix checks imply the full transition and both
boundary rays with no bound on the unknown upper word.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet Plan.Packed

variable {w n t i : Nat} {b : Bool}

theorem Reg.bit (h : Reg b w) : w.testBit 2=b := by
  have e := congrArg (fun x : Nat => x.testBit 2) h
  have l : 2<len b := by cases b <;> decide
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at e
  rw [e]
  cases b <;> decide

theorem Reg.low (h : Reg b w) :
    ∃ j<32, w%2^(len b+5)=tag b+j*2^(len b) := by
  refine ⟨w%2^(len b+5)/2^(len b),?_⟩
  cases b <;> simp [Reg,tag,len] at h ⊢ <;> omega

theorem Cmd.low (c : Cmd) (w n : Nat) :
    c.input w % 2^(52+n)=c.input (w%2^n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<52
  · have h (x : Nat) : (c.input x).testBit i=c.code.testBit i := by
      simpa [bit,Cmd.input] using
        (join_left (L:=1) (x:=c.code) (y:=x) (j:=0) (by decide) a)
    simp [h,Nat.testBit_mod_two_pow,show i<52+n by omega]
  have h (x : Nat) : (c.input x).testBit i=x.testBit (i-52) := by
    simpa [bit,Cmd.input] using
      (join_right (L:=1) (x:=c.code) (y:=x) (j:=0) (i:=i) (n:=52) (by omega))
  simp [h,Nat.testBit_mod_two_pow,show (i-52<n) ↔ i<52+n by omega]

theorem Reg.initial (h : Reg b w) (c : Cmd) :
    c.input w % 2^(span b) ∈ c.guess b := by
  obtain ⟨j,l,e⟩ := h.low
  rw [span,Nat.add_assoc,Cmd.low,e,Cmd.guess]
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr l,rfl⟩

theorem Reg.track (h : Reg b w) (c : Cmd) (ht : t≤52) :
    c.check b (sense w) t (Trace.view (c.input w) (span b) t)=true := by
  have path : ∀ k≤52, c.pick (sense w) (0+k) (Trace.view (c.input w) (span b) k)=true := by
    intro k hk
    rw [Cmd.pick,Nat.zero_add]
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      rw [Trace.bit (by cases b <;> decide),sense,beq_self_eq_true]
    rfl
  simpa only [Nat.zero_add] using Trace.sound (h.initial c) (verified c b (sense w)) path ht

theorem Reg.next (h : Reg b w) (c : Cmd) :
    Reg (c.out b (sense w)) (c.next w) := by
  have a := h.track c (t:=52) (by decide)
  rw [Cmd.check,if_pos rfl,Bool.and_eq_true,beq_iff_eq,Trace.view] at a
  have l : len (c.out b (sense w))≤span b-52 := by
    cases c.out b (sense w) <;> cases b <;> decide
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ l)] at a
  exact a.1

theorem Reg.primed (h : Reg b w) (high : (Cmd.probe.next w).testBit 2=true) :
    Primed (Cmd.probe.next w) := by
  rw [(h.next .probe).bit] at high
  have a := h.track .probe (t:=52) (by decide)
  have l : 12≤span b-52 := by cases b <;> decide
  rw [Cmd.check,if_pos rfl,Bool.and_eq_true,if_pos ⟨rfl,high⟩,Trace.view,
    show 4096=2^12 by decide,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ l)] at a
  simpa only [Cmd.next,Primed,Bool.or_eq_true,beq_iff_eq,or_assoc] using a.2

theorem Reg.shield (h : Reg b w) (c : Cmd) (ht : t<52) :
    ((evolve (c.input w) t).testBit 0,(evolve (c.input w) t).testBit 1)=c.pair t := by
  have a := h.track c (Nat.le_of_lt ht)
  rw [Cmd.check,if_neg (by omega),Bool.and_eq_true,beq_iff_eq] at a
  have low (i : Nat) (hi : i<2) : (evolve (c.input w) t).testBit i=(c.front t).testBit i := by
    rw [←a.1,show 4=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      Trace.bit (by cases b <;> simp [span,len] <;> omega)]
  rw [Cmd.pair,low 0 (by decide),low 1 (by decide)]

theorem Reg.writes (h : Reg b w) :
    (evolve (Cmd.probe.input w) 26).testBit 28=(!b && sense w) := by
  have a := h.track .probe (t:=26) (by decide)
  simp [Cmd.check] at a
  exact (Trace.bit (by cases b <;> decide : 28<span b-26) _).symm.trans a.2

theorem Reg.inverts (h : Reg b w) :
    (evolve (Cmd.probe.input w) 39).testBit 15=(!(!b && sense w)) := by
  have a := h.track .probe (t:=39) (by decide)
  simp [Cmd.check] at a
  exact (Trace.bit (by cases b <;> decide : 15<span b-39) _).symm.trans a.2

end Rule30.Quick.Seven.Library.Pulse.Loop
