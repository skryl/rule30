import Rule30.BobbinRelayRailFifteenGrowthExit

/-!
Scheduled raw observations. For the indefinite train the last bit
can be sampled at one known ray per return. An exit after k returns
implements a threshold test at 2k on a second count. A single earlier
generated site suffices to redirect this outcome in a diagnostic run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem offset (x : Tape) (d r : Nat) :
    passes (steps x d) (d+r)=passes x r := by rw [passes_add,reverse_cancel]

theorem readStored (b : Bool) (k : Nat) :
    atTime (seed b) (date (44+42*k) (2*k+16)) (43+42*k)=(!toggle b k) := by
  have a := (forever b k).1
  rw [show 44+42*k=43+42*k+1 by omega] at a
  have z := Flip.bit a
  rw [show 15*(2*k)+16=28*k+(2*k+16) by omega,offset] at z
  rw [observe _ _ _ _ (by omega) (by omega)]
  exact z

variable {x s : Tape} {n i d k : Nat} {b : Bool}

theorem threshold (h : Loaded (steps x d) (n+1) (result 0 b k) s) :
    passes (steps x d) (30*k+1) n=toggle b k := by
  have a := Fifteen.read h.value (j:=2*k) (by unfold result;omega)
  rw [show 15*(2*k)+1=30*k+1 by omega] at a
  rw [a,result]
  cases toggle b k <;> simp

theorem readExit (b : Bool) (s : Tape) (t : 3≤k) :
    atTime (Flip.init b (exitTape k s)) (date (44+width k) (2*k+78)) (43+width k)=toggle b k := by
  have a := launchExit b s t
  rw [run_eq,show 44+width k=43+width k+1 by omega] at a
  have z := threshold a
  rw [show 30*k+1=time k+(2*k+78) by unfold time;omega,offset] at z
  rw [observe _ _ _ _ (by unfold width;omega) (by omega)]
  exact z

def output (n k : Nat) := n+97+width k
def startDate (n k : Nat) := date (output n k+1) 3
def endDate (n k : Nat) := date (output n k+2) (2*k+81)

theorem readComputed (t : 3≤k) (h : Loaded x n i (Flip.lookup (exitTape k s))) :
    atTime x (startDate n k) (n+13)=(i == 0) ∧
    atTime x (endDate n k) (output n k)=toggle (i == 0) k := by
  have a := computed t h
  rw [run_eq,show n+98+width k=output n k+1 by unfold output;omega] at a
  have z := threshold a
  rw [show 30*k+1=28*k-80+(2*k+81) by omega,offset] at z
  constructor
  · rw [startDate,observe _ _ _ _ (by unfold output;omega) (by unfold output;omega)]
    exact Flip.signal h
  rw [endDate,observe _ _ _ _ (by unfold output width;omega) (by omega)]
  exact z

theorem equalSteps {x y : Tape} {l : Nat} (e : ∀ j<l,x j=y j) (k : Nat) :
    ∀ j<l,steps x k j=steps y k j := by
  induction k with
  | zero => exact e
  | succ k ih => exact Rec.pushSame ih

theorem redirect (t : 3≤k) (h : Loaded x n i (Flip.lookup (exitTape k s))) (v : Bool) :
    startDate n k<endDate n k ∧
    run (Rec.trial (RingScan.row x) (startDate n k) (↑(startDate n k)-↑(n+13:Nat)) v)
      (endDate n k-startDate n k) (↑(endDate n k)-↑(output n k))=toggle v k := by
  let y := Rec.edited x (n+13) (startDate n k) v
  have e : ∀j<output n k+1,y j=replace (passes x 3) (n+13) v j := by
    intro j hj
    simp only [y,Rec.edited,replace,startDate,observe x (output n k+1) 3 j
      (by unfold output;omega) hj]
  have r := intervention t h v
  rw [run_eq,show n+98+width k=output n k+1 by unfold output;omega] at r
  have z := threshold r
  rw [show 30*k+1=time k+(2*k+78) by unfold time;omega,offset] at z
  have a := Rec.elapsed y (output n k+1) (output n k+2) 3 (2*k+78) (output n k)
    (by unfold output width;omega) (by omega) (by omega)
  rw [show 3+(2*k+78)=2*k+81 by omega] at a
  have u : startDate n k<endDate n k := a.1
  refine ⟨u,?_⟩
  rw [←Rec.placed x _ _ _ _ _ (Nat.le_of_lt u)]
  exact a.2.trans ((Rec.equalPasses e _ _ (by omega)).trans z)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
