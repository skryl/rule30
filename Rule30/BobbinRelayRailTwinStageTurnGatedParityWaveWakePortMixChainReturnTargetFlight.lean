import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetMove

/-!
The same moving boundary observations work for every accumulator and both target values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t n : Nat} {b k u v : Bool}

private theorem pair {a c : Bool}
    (h : (strip x o t (n+2) d).take 2=[a,c]) :
    rail x o t d=a ∧ rail x o t (d+1)=c := by
  simpa only [strip,List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] using h

def Saw (x : Row) (o d : Int) (t : Nat) (b : Bool) :=
  rail x o t d=b ∧ rail x o t (d+1)=b

def Path (x : Row) (o d : Int) (t : Nat) :=
  Saw x o (d-3) (t+1) false ∧ Saw x o (d-1) (t+2) true ∧
  Saw x o (d+1) (t+3) false ∧ Saw x o (d+3) (t+4) true ∧
  Saw x o (d+5) (t+5) false

theorem arrival (h : strip x o (t+1) 14 (d-3)=sent b k u v) :
    Path x o d t ∧ block x (o+7) d (t+6)=home k := by
  have a := front_strip x o (t+1) 12 (d-3)
  rw [show d-3+2=d-1 by omega,h] at a
  have c := front_strip x o (t+2) 10 (d-1)
  rw [show d-1+2=d+1 by omega,a] at c
  have e := front_strip x o (t+3) 8 (d+1)
  rw [show d+1+2=d+3 by omega,c] at e
  have f := front_strip x o (t+4) 6 (d+3)
  rw [show d+3+2=d+5 by omega,e] at f
  have g := front_strip x o (t+5) 4 (d+5)
  rw [show d+5+2=d+7 by omega,f] at g
  obtain ⟨p,q,r,s,w⟩ := shift_bit b k u v
  refine ⟨⟨pair (n:=12) (by rw [h];rfl),pair (n:=10) (by rw [a];exact p),
    pair (n:=8) (by rw [c];exact q),pair (n:=6) (by rw [e];exact r),
    pair (n:=4) (by rw [f];exact s)⟩,?_⟩
  rw [w] at g
  simp only [strip,rail,List.cons.injEq,and_true] at g
  rw [block,rail,rail,rail,rail,
    show o+7-↑(t+6 : Nat)+d=o-↑(t+5+1 : Nat)+(d+7) by omega,
    show o+7-↑(t+6 : Nat)+(d+1)=o-↑(t+5+1 : Nat)+(d+7+1) by omega,
    show o+7-↑(t+6 : Nat)+(d+2)=o-↑(t+5+1 : Nat)+(d+7+1+1) by omega,
    show o+7-↑(t+6 : Nat)+(d+3)=o-↑(t+5+1 : Nat)+(d+7+1+1+1) by omega,
    g.1,g.2.1,g.2.2.1,g.2.2.2]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
