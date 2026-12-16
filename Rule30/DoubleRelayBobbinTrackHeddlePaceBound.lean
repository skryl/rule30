import Rule30.DoubleRelayBobbinTrackHeddlePaceWrite

/-! After the finite variable-length reads, contacts still recur
with a uniform upper bound for every continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
open Center.Reverse (word)
set_option Elab.async false

/-- Pull back a disjunction of contact opportunities. -/
def window : Nat → Nat
  | 0 => low 15
  | k+1 => low 15 ||| backward 15 11 (window k)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem checked : any 15 &&& backward 15 22 (window 4) = any 15 := by
  decide +kernel

variable {x : Row} {n t : Nat}

private theorem opens (h : Hold.Safe x true)
    (g : (window n).testBit (word x 3 15)=true) :
    ∃j, j≤n ∧ contact x j := by
  induction n generalizing x with
  | zero => exact ⟨0,by decide,(low_iff x (by decide : 4≤15)).mp g⟩
  | succ n ih =>
    rw [window,Nat.testBit_or,Bool.or_eq_true] at g
    rcases g with g|g
    · exact ⟨0,by omega,(low_iff x (by decide)).mp g⟩
    have z := projected h g
    obtain ⟨j,l,d⟩ := ih (h.cycle 1) z
    refine ⟨1+j,by omega,?_⟩
    rw [contact,show 11*(1+j)=11*1+11*j by omega,run_add]
    exact d

/-- Each interval of five turns from the second return contains a contact. -/
theorem bound (h : Hold.Safe x true) (l : 2≤n) :
    ∃j, n≤j ∧ j≤n+4 ∧ contact x j := by
  have d := h.cycle (n-2)
  let y := run x (11*(n-2))
  have z := congrArg (fun w => Nat.testBit w (word y 3 15)) checked
  dsimp only at z
  rw [Nat.testBit_and,belongs d (by decide),Bool.true_and] at z
  have e := projected d z
  obtain ⟨j,p,q⟩ := opens (d.cycle 2) e
  refine ⟨n+j,by omega,by omega,?_⟩
  rw [contact,show 11*(n+j)=11*(n-2)+11*2+11*j by omega,run_add,run_add]
  exact q

/-- All later unlabelled pulses, with their spacing. -/
theorem again (h : Hold.Safe x true) (l : 11≤t) (g : signal x t) :
    (∀u, t<u → u<t+22 → ¬signal x u) ∧ ∃u, t+22≤u ∧ u≤t+55 ∧ signal x u := by
  rw [report h] at g
  constructor
  · intro u b c d
    rw [report h] at d
    have e : u/11=t/11+1 := by omega
    rw [e] at d
    exact noNext h g.2 d.2
  obtain ⟨j,a,b,c⟩ := bound h (n:=t/11+1) (by omega)
  have e : j≠t/11+1 := fun f => noNext h g.2 (f ▸ c)
  refine ⟨11*j+3,by omega,by omega,?_⟩
  rw [report h,show (11*j+3)/11=j by omega]
  exact ⟨by omega,c⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace
