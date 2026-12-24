import Rule30.CouplerStripeSwitchRegisterBackground

/-! The marker is recognized directly. No time measurement,
address steering or comparison of old rows is part of this test. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program)
variable {w n : Nat} {m : Row} {a : Program} {p : Bool × Bool}

theorem Comes.noHit (h : Comes a n p) (t : Nat) (u : t<time n-90) :
    ¬hit (load w m a) t := by
  have b : read (load w m a) t=read (idle w m) t := by
    apply Arrival.encode
    intro i l
    exact h.wait _ _ (by omega)
  unfold hit
  rw [b]
  exact clear w m t

theorem Comes.view (h : Comes a n p) (i : Nat) (u : i≤79) :
    read (load w m a) (time n-90+i)=sample p i := by
  have z := h.bound
  apply Nat.eq_of_testBit_eq
  intro j
  rw [read,Plan.Packed.pack_bit,sample,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Arrival.location]
  by_cases l : j<12
  · rw [h.settled _ _ (128+↑(2*i+j:Nat)) (by omega) (by omega) (by omega) (by omega),
      show (time n-90+i)%14=(8+i)%14 by unfold time at *;omega]
  rw [decide_eq_false l]
  rfl

theorem Comes.trigger (h : Comes a n p) (w : Nat) (m : Row) :
    first (load w m a) (time n-11) ∧
    read (load w m a) (time n-11)=marker p ∧
    wires (right (load w m a) (time n-11))=p := by
  have z := h.bound
  have e : time n-90+79=time n-11 := by omega
  have c : time n-84+73=time n-11 := by omega
  have v := h.view (w:=w) (m:=m) 79 (by decide)
  have b := h.controls (w:=w) (m:=m) 73 (by decide)
  rw [e,(literal p).1] at v
  rw [c,(literal p).2] at b
  refine ⟨⟨?_,?_⟩,v,b⟩
  · unfold hit
    rw [←e,h.view 79 (by decide)]
    exact unique p ⟨79,by decide⟩
  intro t l
  by_cases d : t<time n-90
  · exact h.noHit t d
  let i := t-(time n-90)
  have u : i<79 := by unfold i;omega
  unfold hit
  have f := unique p ⟨i,by omega⟩
  change token (sample p i)=decide (i=79) at f
  rw [show t=time n-90+i by unfold i;omega,h.view i (by omega),f,
    decide_eq_false (by omega)]
  decide

end Rule30.WriteChain.Switch.Register
