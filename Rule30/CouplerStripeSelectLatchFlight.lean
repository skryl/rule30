import Rule30.CouplerStripeSelectLatchPad

/-! At the start of each collision the actual address and stored value occupy moving sites 16 and 22, with a high marker on site 17. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

variable {x y : Row} {i : Int} {n : Nat} {r : Op} {b p : Bool}

theorem travel (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i)
    (t : Nat) (e : t≤delay n-8) :
    Match (right x t) (port i n-2*↑t) (Trail.fly (Trail.bits x (port i n)) t) 10 := by
  have a := large n
  induction t with
  | zero => rw [Switch.Register.start,Trail.fly];simpa using Trail.packedAt x (port i n)
  | succ t ih =>
    rw [Trail.fly,show port i n-2*↑(t+1:Nat)=port i n-2*↑t-2 by omega]
    apply Trail.front (ih (by omega))
    · exact idle h l t _ (by unfold port;omega) (by omega)
    exact idle h l t _ (by unfold port;omega) (by omega)

theorem arrive (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i) :
    ∃ z,Match (right x (delay n-8)) (i+16) (code b p z) 10 := by
  have e := large n
  obtain ⟨z,g⟩ := identify h.carry
  have a := travel h l (delay n-8) (Nat.le_refl _)
  rw [show port i n-2*↑(delay n-8:Nat)=i+16 by unfold port;omega] at a
  exact ⟨z,by rw [←g];exact a⟩

theorem pins (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i) :
    Command (right x (delay n-8)) (i+16) b ∧ right x (delay n-8) (i+22)=p := by
  obtain ⟨z,a⟩ := arrive h l
  obtain ⟨u,v,w⟩ := visible b p z
  rw [show i+22=i+16+6 by omega]
  exact ⟨⟨by simpa using (a 0 (by decide)).trans u,(a 1 (by decide)).trans v⟩,
    (a 6 (by decide)).trans w⟩

theorem packet (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i) :
    ∃ z,Match (right x (delay n)) i (frame r (code b p z)) 10 := by
  have e := large n
  obtain ⟨z,g⟩ := arrive h l
  have a : Match (right x (delay n-8)) i (word r ||| (code b p z <<< 16)) 26 := by
    intro k u
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases a : k<16
    · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,ready h l k a]
    have d : (word r).testBit k=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width r)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [d,Bool.false_or,decide_eq_true (by omega),
      Bool.true_and,show i+↑k=i+16+↑(k-16:Nat) by omega,g _ (by omega)]
  refine ⟨z,?_⟩
  intro k u
  have w := sound a 8 k (by omega)
  rw [←Switch.Register.add,show delay n-8+8=delay n by omega] at w
  rw [frame,show 1024=2^10 by rfl,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact w

end Rule30.WriteChain.Select.Latch
