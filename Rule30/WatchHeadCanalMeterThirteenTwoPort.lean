import Rule30.WatchHeadCanalMeterThirteenTwoFlow

/-! The low-active mark port has no guard to its east.
A high instead returns a normal singleton with packed value 22.
Full silence uses the sender's stronger field at that tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet

def Port (x : Row) (b : Bool) := Lower x 0 6 ∧ Has x 1 6 (if b then 12 else 44)
def inlet : Bool → Nat → Stage
  | true, 0 => ⟨0,0,[12]⟩
  | true, 1 => ⟨0,0,[55,23]⟩
  | true, 2 => ⟨0,0,[16,48]⟩
  | true, 3 => ⟨0,0,[57,25]⟩
  | true, 4 => ⟨0,0,[46,14]⟩
  | true, _ => ⟨0,0,[19,51,35]⟩
  | false, 0 => ⟨0,0,[44]⟩
  | false, 1 => ⟨0,0,[39]⟩
  | false, 2 => ⟨0,0,[56]⟩
  | false, 3 => ⟨0,0,[13]⟩
  | false, 4 => ⟨0,0,[20,52]⟩
  | false, _ => ⟨0,0,[54,22]⟩

variable {x : Row} {p : Data} {b : Bool}

theorem Port.advance (a : Port x b) :
    trace x 0 6 5 ∧ (inlet b 5).holds (run x 5) 0 := by
  have u : ∀c : Bool,∀i : Fin 5,
      (inlet c i.val).valid (inlet c (i.val+1)) (6+i.val)=true := by decide +kernel
  have g (i : Nat) (l : i≤5) :
      Lower (run x i) 0 (6+i) ∧ (inlet b i).holds (run x i) 0 := by
    induction i with
    | zero =>
      cases b
      · exact ⟨a.1,44,by decide,a.2⟩
      exact ⟨a.1,12,by decide,a.2⟩
    | succ i ih =>
      obtain ⟨h,j⟩ := ih (by omega)
      exact (Stage.advance h j (u b ⟨i,l⟩)).2
  obtain ⟨r,s⟩ := g 5 (by decide)
  refine ⟨⟨?_,r⟩,s⟩
  intro i l
  obtain ⟨h,j⟩ := g i (by omega)
  exact ⟨h,(Stage.advance h j (u b ⟨i,l⟩)).1⟩

theorem Port.send (a : Port x true) : trace x 0 6 5 ∧ Fire (run x 5) := by
  obtain ⟨h,i,e,r⟩ := a.advance
  have k : ∀v∈(inlet true 5).free,((inlet true 5).val v).testBit 0=true := by decide
  exact ⟨h,h.2,(r 0 (by decide)).symm.trans (k i e)⟩

theorem Port.reset (a : Port x false) : trace x 0 6 5 ∧
    Admitted (run x 5) ∧ Has (run x 5) 1 5 22 := by
  obtain ⟨h,i,e,r⟩ := a.advance
  have k : ∀v∈(inlet false 5).free,(inlet false 5).val v%2^5=22 := by decide
  have f : Has (run x 5) 1 5 22 := by
    intro j l
    rw [←k i e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact r _ (by change _<6;omega)
  exact ⟨h,⟨h.2,.inr ⟨22,by decide,f⟩⟩,f⟩

theorem At.port (a : At x 8 p) : Port x (positive p) := by
  obtain ⟨h,z,e,r⟩ := a
  have d (q : Data) :
      ∀v∈frame 8 q,v%2^6=(if positive q then 12 else 44) := by
    rcases q with ⟨k,l⟩
    cases k <;> cases l <;> decide +kernel
  refine ⟨h.phase (by decide),?_⟩
  intro i l
  rw [←d p z e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact r _ (by omega)

theorem Port.set (a : Port x b) (v : Bool) : Port (trial x 6 (!v)) v := by
  have k : ∀i : Fin 6, (if v then 12 else 44 : Nat).testBit i.val=
      if i.val=5 then !v else (if b then 12 else 44 : Nat).testBit i.val := by
    cases b <;> cases v <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro i;rw [trial,if_neg (by omega),a.1]
  intro i l
  simp only [trial,show (1:Int)+↑i=6 ↔ i=5 by omega,←a.2 i l]
  exact k ⟨i,l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
