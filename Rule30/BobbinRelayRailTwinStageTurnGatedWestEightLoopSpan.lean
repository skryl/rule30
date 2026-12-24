import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopOrbit

/-! Sixteen cells in each phase determine the simultaneous extension
of all the western profiles by one more cell. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} {a : Control n} {k l : Nat}

def Span (a : Control n) (k l : Nat) :=
  ∀q : Fin n, ∀i : Nat, i<16 → tape a q (k+1+i)=tape a q (l+1+i)

theorem window (a : Control n) (q : Fin n) (k i : Nat) (li : i≤k+16) :
    (trail (header a q) (tape a (a.next q)) k).testBit i=tape a q (k+16-i) := by
  rw [trailBit _ _ _ _ li]
  exact congrFun (equation a q).symm _

theorem shadow {u v : Nat} (e : ∀i : Nat,i<16 → u.testBit i=v.testBit i) :
    (evolve (u<<<1) 8).testBit 0=(evolve (v<<<1) 8).testBit 0 := by
  let x : Row := fun i => (v<<<1).testBit i.toNat
  have b (i : Nat) (_ : i<17) : (v<<<1).testBit i=x (0+↑i) := by simp [x]
  have g (i : Nat) (li : i<17) : (u<<<1).testBit i=x (0+↑i) := by
    rw [←b i li,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    cases i with
    | zero => rfl
    | succ i => rw [e _ (by omega)]
  exact (clock _ _ _ _ g 8 0 (by decide)).trans (clock _ _ _ _ b 8 0 (by decide)).symm

theorem extend (h : Span a k l) (q : Fin n) : tape a q (k+17)=tape a q (l+17) := by
  let v := trail (header a q) (tape a (a.next q))
  have b (i : Nat) (li : i<16) : (v k).testBit i=(v l).testBit i := by
    unfold v
    rw [window _ _ _ _ (by omega),window _ _ _ _ (by omega),
      show k+16-i=k+1+(15-i) by omega,show l+16-i=l+1+(15-i) by omega]
    exact h q _ (by omega)
  have z : tape a (a.next q) (k+8)=tape a (a.next q) (l+8) := h _ 7 (by decide)
  have w (j : Nat) : tape a q (j+17)=(v (j+1)).testBit 0 :=
    (window a q (j+1) 0 (by omega)).symm
  rw [w k,w l]
  change (insert (v k) (tape a (a.next q) (k+8))).testBit 0=
    (insert (v l) (tape a (a.next q) (l+8))).testBit 0
  simp only [insert,shadow b,z,Nat.testBit_xor,Nat.testBit_shiftLeft]
  rfl

theorem shift (h : Span a k l) : Span a (k+1) (l+1) := by
  intro q i li
  by_cases r : i=15
  · subst i
    exact extend h q
  rw [show k+1+1+i=k+1+(i+1) by omega,show l+1+1+i=l+1+(i+1) by omega]
  exact h q _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
