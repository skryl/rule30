import Rule30.BobbinRelayRailTwinStageTurnGatedParityLoad

/-!
The pulse counter starts on tick four. Its first low and the later marker can both
be read on the actual row. No exterior intervention selects the gate inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {b : Bool} {f : Program} {k : Nat}

theorem arrival (l : Legal ⟨0,b⟩ f k) :
    Ready (steps (source b f k) (time (count b f k))) (cut k)
      (odd (count b f k)) (result b f k).b := by
  have h := port l
  rw [time,steps_add]
  refine ⟨by unfold cut;omega,?_,h.mark⟩
  have e (r : Nat) : past pulse (15*r)=train pulse [] r := by
    unfold past part
    rw [show 15*r%15=0 by omega,show 15*r/15=r by omega]
    rfl
  rw [Repeat.before,h.train,e,Repeat.before,h.incoming,source,Rec.tail,start,cycles]

theorem stamp (r : Nat) : date r=time r + delay (odd r) := by
  unfold date time delay odd
  split <;> rename_i h <;> simp at h <;> omega

theorem parity (r k : Nat) : address k r%2=0 := by
  unfold address date cut
  omega

theorem actual (x : Tape) (t i : Nat) :
    Rule30.run (RingScan.row x) t (↑t-↑i)=steps x t i := by
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add]

theorem released (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    let y := initial b f k
    (∀j≤r,Rule30.run y (time j) (↑(time j)-↑(cut k)+1)=(j != r)) ∧
    Rule30.run y (time r+5) (↑(time r+5)-↑(cut k)+2)=(result b f k).b := by
  have e : Seen (steps (source b f k) 4) 0 (cut k)
      ⟨count b f k,(result b f k).b⟩ := by
    have h := port l
    apply sample (j:=0) (by unfold cut;omega)
    rw [Nat.zero_add]
    exact h
  simp only [Seen,Nat.zero_add] at e
  dsimp only [initial]
  have v : 2≤cut k := by unfold cut;omega
  constructor
  · intro j h
    rw [show (↑(time j):Int)-↑(cut k)+1=↑(time j)-↑(cut k-1) by omega,actual,
      time,steps_add]
    exact e.1 j h
  let t := time (count b f k)+5
  rw [show (↑t:Int)-↑(cut k)+2=↑t-↑(cut k-2) by omega,actual,time,
    Nat.add_assoc,steps_add]
  exact e.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
