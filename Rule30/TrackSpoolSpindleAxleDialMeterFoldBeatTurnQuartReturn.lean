import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartWrite

/-!
The whole eastern half-line, including all 195 occupied rays of
the encoding, is again an initial condition at the next poll.
This stronger invariant can be used after a local edit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6700

def Fits (z : Row) (s : Reg) := Agree z (board s) 6

theorem baseWords (t : Nat) (l : t=0 ∨ t=96) :
    Has (frame base (12+t)) 57 144 (Drive.stock 0) := by
  let s : Pulse.State := ⟨false,false,false,false⟩
  have h := (Tempo.live 1 false s).1
  have a : Has (frame (Tempo.board 1 false s) (12+t)) 57 144 (Drive.stock 0) := by
    rw [Ruler.add]
    rcases l with rfl | rfl
    · rw [Ruler.origin]
      have q := h.bank (k:=0) (by omega)
      rw [Nat.mul_zero,Ruler.origin] at q
      exact q
    have q := (At.next (n:=127) h).bank (k:=0) (by omega)
    rw [Nat.mul_zero,Ruler.origin] at q
    exact q
  intro i u
  rw [a _ u]
  symm
  apply light_cone
  intro j _ q
  exact Tempo.common _ _ _ (by unfold Dual.tap pads;omega)

theorem basePeriod : Agree (frame base (12+96)) (frame base 12) 57 := by
  intro i r
  by_cases q : i<201
  · have a := (baseWords 96 (Or.inr rfl) (i-57).toNat (by omega)).symm.trans
      (baseWords 0 (Or.inl rfl) _ (by omega))
    rw [show (57:Int)+↑(i-57).toNat=i by omega] at a
    exact a
  exact (repeat12 9 i (by omega)).trans (after12 i (by omega)).symm

theorem baseRepeat (k : Nat) : Agree (frame base (12+96*k)) (frame base 12) 57 := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact fun _ _=>rfl
  | succ k ih =>
    intro i l
    have b := ih.front 96 i l
    rw [←Ruler.add,←Ruler.add,show 12+96*k+96=12+96*(k+1) by omega] at b
    exact b.trans (basePeriod _ l)

theorem bankPeriod (p : Script) : Agree (frame (bank p) 12288) (bank (rotate p)) 57 := by
  intro i l
  have a := (baseRepeat 128).front (phase p) i l
  rw [←Ruler.add,←Ruler.add,
    show 12+96*128+phase p=12+phase p+12288 by omega,Ruler.add] at a
  rw [bank,bank,steady]
  exact a

theorem whole (s : Reg) : Fits (frame (board s) 12288) s.next := by
  intro i l
  by_cases q : i<57
  · have a := (step (init s).1 (init s).2).2 (i-6).toNat (by omega)
    rw [show (6:Int)+↑(i-6).toNat=i by omega] at a
    rw [a.symm]
    rw [board,if_neg (by omega),if_pos q]
  have g : Agree (board s) (bank s.script) 57 := by
    intro j r;rw [board,if_neg (by omega),if_neg (by omega)]
  rw [g.front _ _ (by omega),bankPeriod _ _ (by omega)]
  symm
  rw [board,if_neg (by omega),if_neg q]
  rfl

variable {z : Row} {s : Reg}

theorem Fits.after (h : Fits z s) (k : Nat) : Fits (frame z (time k)) (exec s k) := by
  induction k with
  | zero => rw [time,Nat.mul_zero,Ruler.origin,exec];exact h
  | succ k ih =>
    rw [show time (k+1)=time k+12288 by unfold time;omega,Ruler.add,exec]
    intro i l
    exact (Agree.front ih _ i l).trans (whole (exec s k) i l)

theorem returns (s : Reg) (k : Nat) : Fits (frame (board s) (time k)) (exec s k) :=
  Fits.after (s:=s) (fun _ _=>rfl) k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
