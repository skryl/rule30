import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveCommand

/-!
Each update is the incoming operand of the next instruction. Every prescribed pair of operand cells is observed on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {t : Nat} {w : Cmd} {ws : List Cmd}

theorem execute (h : west x o t=panel t (w::ws)) :
    west x o t 0=w.a ∧ west x o t 1=w.b ∧
    rail x o (t+1) 1=w.play (rail x o t 1) ∧
    west x o (t+1)=panel (t+1) ws := by
  rw [update,shift,h,next]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem runTo (h : west x o t=panel t ws) :
    rail x o (t+ws.length) 1=fold (rail x o t 1) ws ∧
    west x o (t+ws.length)=band (t+ws.length) := by
  induction ws generalizing t with
  | nil => exact ⟨rfl,h⟩
  | cons w ws ih =>
    obtain ⟨_,_,e,v⟩ := execute h
    rw [List.length_cons,show t+(ws.length+1)=t+1+ws.length by omega,
      fold,←e]
    exact ih v

theorem programPrefix (l : List Cmd) (h : west x o t=panel t (l++ws)) :
    rail x o (t+l.length) 1=fold (rail x o t 1) l ∧
    west x o (t+l.length)=panel (t+l.length) ws := by
  induction l generalizing t with
  | nil => exact ⟨rfl,h⟩
  | cons w l ih =>
    obtain ⟨_,_,e,v⟩ := execute (ws:=l++ws) (w:=w) h
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega,
      fold,←e]
    exact ih v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
