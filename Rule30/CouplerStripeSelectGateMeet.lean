import Rule30.CouplerStripeSelectGateApproach

/-! The collision consumes both inputs on a single orbit. After four additional ticks all sixteen choices give a reusable command. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

variable {x y : Row} {i : Int} {n : Nat} {f : Table} {c p : Bool}

theorem join (h : Dock x (build y i f n) (port i n) c) (l : 0≤i) :
    Match (right x (delay n-8)) i (pattern f ||| (arrival x i n <<< 16)) 26 := by
  have e := large n
  have g := transport h l (delay n-8) (Nat.le_refl _)
  rw [show port i n-2*↑(delay n-8:Nat)=i+16 by unfold port;omega] at g
  intro k u
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases a : k<16
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,ready h l k a]
  have d : (pattern f).testBit k=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short f)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [d,Bool.false_or,decide_eq_true (by omega),
    Bool.true_and,arrival,show i+↑k=i+16+↑(k-16:Nat) by omega,g _ (by omega)]

theorem packet (h : Dock x (build y i f n) (port i n) c) (l : 0≤i) :
    Match (right x (delay n)) i (frame f (arrival x i n)) 10 := by
  have e := large n
  intro k u
  have a := sound (join h l) 8 k (by omega)
  rw [←Switch.Register.add,show delay n-8+8=delay n by omega] at a
  rw [frame,show 1024=2^10 by rfl,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact a

theorem shield (l : Lower x y i)
    (a : Wall f x i) (b : Wall f y i) (t : Nat) (e : t≤4) :
    Lower (right x t) (right y t) i := by
  induction t with
  | zero => rwa [Switch.Register.start,Switch.Register.start]
  | succ t ih =>
    have w (k : Int) (u : 0≤k) (v : k<i+2) : right x t k=right y t k := by
      by_cases h : k<i
      · exact ih (by omega) k u h
      rw [show k=i+↑(k-i).toNat by omega,
        a t (by omega) _ (by omega),b t (by omega) _ (by omega)]
    intro k u v
    rw [advance,advance,w k u (by omega),w _ (by omega) (by omega),
      w _ (by omega) (by omega)]

theorem operate (h : Dock x (build y i f n) (port i n) c) (l : 0≤i)
    (a : x (port i n+2)=p) (d : x (port i n+3)=p) (e : x (port i n+4)=false) :
    Dock (right x (delay n+4)) y i (f c p) := by
  obtain ⟨z,g⟩ := identify h a d e
  have u := packet h l
  rw [g] at u
  rw [Switch.Register.add]
  refine ⟨?_,answer u⟩
  intro k j v
  rw [shield (future h) (wall u) (fourReady _ _ _) 4 (by decide) k j v]
  exact low (j:=i) (blank i (shortBase f)) (by omega) y 4 k j v

end Rule30.WriteChain.Select.Gate
