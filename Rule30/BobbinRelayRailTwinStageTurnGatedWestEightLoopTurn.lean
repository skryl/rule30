import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopLimit

/-! The complete western half evolves into the next prescribed
phase for every eastern row. The program never has to be resupplied. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} {a : Control n} {q : Fin n} {x : Row} {o : Int}

def At (a : Control n) (q : Fin n) (x : Row) (o : Int) := Edge x o (tape a q)

theorem fit (a : Control n) (q : Fin n) : Fits (tape a q) (a.op q).m.castSucc := by
  intro i l
  have b := (pieces (a.op q).m (a.op q).u (a.op (a.next q)).m.castSucc).2
  change header a q/2^9=state (a.op q).m at b
  have h := congrArg (fun v : Nat => v.testBit (7-i)) b
  change (header a q/2^9).testBit (7-i)=(state (a.op q).m).testBit (7-i) at h
  rw [Nat.testBit_div_two_pow,show 7-i+9=16-i by omega] at h
  rw [equation a q,pull,if_pos (by omega)]
  exact h

theorem rotate (h : At a q x o) : At a (a.next q) (Rule30.run x 8) (o-1) := by
  rw [At,equation a q] at h
  exact link (c:=a.op q) h (fit a (a.next q))

theorem read (h : At a q x o) (i : Nat) (l : i<9) :
    x (o-9+↑i)=(token (a.op q)).testBit i := by
  have b := (pieces (a.op q).m (a.op q).u (a.op (a.next q)).m.castSucc).1
  change header a q/2^8=token (a.op q) at b
  rw [←b,Nat.testBit_div_two_pow,show o-9+↑i=o-1-↑(8-i : Nat) by omega,
    h _,equation a q,pull,if_pos (by omega),show 16-(8-i)=i+8 by omega]

def launch (a : Control n) (q : Fin n) (x : Row) : Row :=
  fun i => if i<0 then tape a q (-1-i).toNat else x i

theorem place (a : Control n) (q : Fin n) (x : Row) : At a q (launch a q x) 0 := by
  intro i
  rw [launch,if_pos (by omega),show ((-1:Int)-(0-1-↑i)).toNat=i by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
