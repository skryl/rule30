import Rule30.PentaTollSwiftBootLoopResult
import Rule30.PentaTollSwiftRingSource

/-! A finite table for the contacts at 220 and 226. The numerical
equality on four rows is kept separate from the all-time alarm
proof. Six slots determine the first pickup and nine suffice for
both. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Loop
open Rule30.HiddenTile
open Routing.Op (Pins)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def east (c : Bool) := [false,false,false,false,false,c]
def board (b c : Bool) := row b (east c)
def trial (n : Nat) (b c : Bool) : Row := fun i =>
  if i < -↑(344+139074*n:Nat) then false
  else if i< -59 then Ring.west (build Send.cards (Send.menu none) 0 n) (i+59)
  else board b c i

theorem westPins {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (Ring.west x) (285+n) (Ring.west y) := by
  intro i l u
  rw [Ring.west,Ring.west]
  apply Birch.sameUnder _ _ _ _ (by omega)
  intro k r g
  rw [Fir.view,Fir.view]
  exact Eye.endPins h _ (by omega) (by omega)

theorem agrees (n : Nat) (b c : Bool) (i : Int) (l : -↑(344+139074*n:Nat)≤i) :
    trial n b c i=board b c i := by
  rw [trial,if_neg (by omega)]
  split
  · rename_i a
    rw [board,row,if_pos (by omega),left,if_pos a,wall]
    exact (westPins (pins Send.cards (Send.menu none) 0 n) (i+59) (by omega) (by omega)).symm
  rfl

theorem finite (b c : Bool) :
    first (board b c)=run (trial 6 b c) 834444 220 ∧
    first (board b c)=run (trial 9 b c) 834444 220 ∧
    second (board b c)=run (trial 9 b c) 1251666 220 :=
  ⟨(cone (agrees 6 b c) _ _ (by omega)).symm,(cone (agrees 9 b c) _ _ (by omega)).symm,
    (cone (agrees 9 b c) _ _ (by omega)).symm⟩

theorem sites (b c : Bool) : board b c 220=b ∧ board b c 226=c := by
  refine ⟨read b _,?_⟩
  rw [board,row,if_neg (by decide),if_neg (by decide),dif_pos (by change 5<6;decide)]
  rfl

theorem other (b c d e : Bool) (i : Int) (l : i≠220) (r : i≠226) :
    board b c i=board d e i := by
  by_cases g : i<220
  · rw [board,board,row,row,if_pos g,if_pos g]
  by_cases a : 226<i
  · rw [board,board,row,row,if_neg g,if_neg g,if_neg l,if_neg l,
      dif_neg (by simp [east];omega),dif_neg (by simp [east];omega)]
  rcases (show i=221 ∨ i=222 ∨ i=223 ∨ i=224 ∨ i=225 by omega)
    with rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The eight raw values checked by the separate finite orbit replay. -/
def Check : Prop := ∀b c : Bool,
  run (trial 9 b c) 834444 220=(b==c) ∧ run (trial 9 b c) 1251666 220=true

theorem truth (h : Check) (b c : Bool) :
    first (board b c)=(b==c) ∧ second (board b c)=true :=
  ⟨(finite _ _).2.1.trans (h b c).1,(finite _ _).2.2.trans (h b c).2⟩

theorem xor (h : Check) (b c : Bool) (t : Nat) :
    sparse (run (board b c)) t ↔ t=1263245 ∧ b≠c := by
  have e : sparse (run (board b c)) t ↔
      t=1263245 ∧ first (board b c)=false ∧ second (board b c)=true := alarm _ _ _
  rw [e,(truth h b c).1,(truth h b c).2]
  simp

theorem halting (h : Check) (x y : Nat) :
    let v := rig.row (decide (0<x)::east (decide (0<y)))
    plate.eventually v ↔ Two.CM.Terminates Ring.test ⟨0,x,y⟩ := by
  rw [installed,Ring.source]
  constructor
  · rintro ⟨t,f⟩
    exact ((xor h _ _ t).mp ((detector _ _ t).mpr f)).2
  intro z
  exact ⟨1263245,(detector _ _ _).mp ((xor h _ _ _).mpr ⟨rfl,z⟩)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Loop
