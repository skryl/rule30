import Rule30.DoubleRelayBobbinTrackPostBugleStockPhase

/-! A six-tick cycle loses 35 sites in the moving frame.
For an arbitrary western boundary, moving it back at most 100
sites puts it in the required phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.SixRecovery
open Center.Reverse
open Ruler
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

def cost (t : Nat) := 100+35*(t/6)+24*(t%6)

variable {x : Row} {t : Nat} {a : Int}

theorem six (h : Clear x (t+6) a) (e : (95+a+11*↑(t+6:Nat))%101=2) :
    Clear x t (a-35) := by
  obtain ⟨u,v,w,p,q,r⟩ := table
  have z := pull h e u
  have z := pull z (by omega) v
  have z := pull z (by omega) w
  have z := pull z (by omega) p
  have z := pull z (by omega) q
  have z := pull z (by omega) r
  rwa [show a-↑(4:Nat)-↑(3:Nat)-↑(8:Nat)-↑(5:Nat)-↑(9:Nat)-↑(6:Nat)=a-35 by omega] at z

theorem cycle (n : Nat) (h : Clear x (t+6*n) a)
    (e : (95+a+11*↑(t+6*n:Nat))%101=2) : Clear x t (a-35*n) := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [show t+6*(n+1)=t+6*n+6 by omega] at h
    have z := ih (six h (by omega)) (by omega)
    rwa [show a-35-35*↑n=a-35*↑(n+1:Nat) by omega] at z

theorem recover (x : Row) (t : Nat) (a : Int)
    (h : ∀j<a,frame x t j=stock t j) :
    ∀j<a-↑(cost t),x j=stock 0 j := by
  let b := a-((95+a+11*↑t-2)%101)
  have w : Clear x (t%6+6*(t/6)) b := by
    rw [show t%6+6*(t/6)=t by omega]
    intro j r
    exact h j (by unfold b at *;omega)
  have z := cycle (t/6) w (by unfold b;omega)
  intro j u
  exact recover_left x _ _ z _ (by unfold b cost at *;omega)

theorem bound (t : Nat) : 6*cost t≤35*t+1145 := by
  unfold cost
  omega

theorem seven (t : Nat) (h : 1145≤t) : cost t≤6*t := by
  have := bound t
  omega

end Rule30.Rotor.Front.Pair.Compass.SixRecovery
