import Rule30.WatchHeadEquityGain

/-!
At the last strictly positive test of a 01 card the written lower
operand is zero. A single-site replacement by one reverses the late
read and gives U two units instead of one. After another V step the
next zero test at the same site and time now gives the other answer.
-/
namespace Rule30.HeadEquity
open Ruler (frame add)
open Quad.Glider
open Quad.Glider.Tally (Machine Pending rest request)
open HeadRates (shift)

variable {x : Row} {n r : Nat} {p : Tape} {s : State}

set_option maxRecDepth 16000 in
private theorem highGain (h : Machine x (edge r) false (cards p r)) (m : p r=(false,true)) :
    Machine (frame (request x (edge r)) 920) (edge r-2524) true (rest (cards p r) 1) := by
  let j := edge r
  have a : cards p r 0=.probe false true := by rw [(first p r).1,m]
  have g : Tally.Input x (j-2524) false true := by
    apply Tally.Input.ofPair
    · rw [←a];exact h.bank.first
    rw [Int.sub_add_cancel]
    exact h.mark
  have eq : Tally.put (frame x 1035) (j-2524) false true=request x j := by
    have u : Courier.set (frame x 1035) (j-2524+1145) false=frame x 1035 := by
      funext i
      rw [Courier.set]
      split
      next e => rw [e,g.held.1]
      rfl
    rw [Tally.put,u,show j-2524+1144=j-1380 by omega]
    rfl
  have u := Tally.reload g.before false true
  rw [eq] at u
  obtain ⟨b,d⟩ := Tally.relayPass u
  have f : Table.Stable (request x j) (j-2524) 44 920 := by
    intro i hi
    change Packet.Has _ _ _ (Tally.clock i)
    rw [Tally.clock_eq (s:=1035+i) (by omega),Tally.clock,show 44+(1035+i)=1079+i by omega]
    exact b _ hi
  have v := h.step.quiet
  rw [a] at v
  have l := h.bank.tail.wait (Tally.phase_zero false) (t:=1035)
    (fun i hi => v i (Nat.lt_trans hi (by decide)))
  have e : Courier.Below (request x j) (frame x 1035) (j-2524) := by
    intro i hi
    rw [request,Courier.set,if_neg (by omega)]
  exact ⟨d,((l.keep e).wait (by decide) f).align (by decide)⟩

theorem amplify (h : Machine x (edge r) false (cards p r)) (m : p r=(false,true)) :
    let j := edge r
    let z := request x j
    frame x 1035 (j-1380)=false ∧
    frame x 1102 (j-1412)=false ∧ frame z 67 (j-1412)=true ∧
    frame x 1932 (j-2581)=false ∧ frame z 920 (j-2581)=true ∧
    Pending (frame z 2783) (edge (r+1)) 2 (cards p (r+1)) := by
  have a : cards p r 0=.probe false true := by rw [(first p r).1,m]
  obtain ⟨b,c,d,e,f,_⟩ := h.relay a (first p r).2
  have u := advance (highGain h m)
  rw [←add] at u
  exact ⟨b,c,d,e,f,u⟩

theorem Engine.boost (h : Engine x n p s) (eq : s.u=s.v) (m : p s.r=(false,true)) :
    let j := edge s.r
    let v := shift x s.time
    let z := request v j
    frame v 1035 (j-1380)=false ∧
    frame v 1102 (j-1412)=false ∧ frame z 67 (j-1412)=true ∧
    frame v 1932 (j-2581)=false ∧ frame z 920 (j-2581)=true ∧
    (s.next p).u=s.u+1 ∧
    Engine (fork x s 1035 (j-1380) true) n p (adjusted s 2) := by
  obtain ⟨a,b,c,d,e,f⟩ := amplify (active h.low eq) m
  exact ⟨a,b,c,d,e,by rw [(State.equal p eq).1,m];rfl,
    h.amend (by decide) (by unfold edge;omega) (by decide) f⟩

theorem Engine.different (h : Engine x n p s) (eq : s.u=s.v) (m : p s.r=(false,true)) :
    let y := fork x s 1035 (edge s.r-1380) true
    let i := edge (s.r+1)+↑s.time+3863
    Rule30.run x 3866 i=true ∧ Rule30.run y 48 i=false := by
  have g := h.step
  have a := (h.boost eq m).2.2.2.2.2.2
  have u := g.nextTest
  have v := a.nextTest
  have r : (s.next p).u≠(s.next p).v := by
    have t := (State.equal p eq).2.2.2.2
    rwa [State.zero,decide_eq_false_iff_not] at t
  have z : (adjusted s 2).u≠(adjusted s 2).v := by simp [adjusted]
  have d : edge ((s.next p).next p).r+↑((s.next p).next p).time-1=
      edge (s.r+1)+↑s.time+3863 := by
    rw [(g.valid.positive p r).2.2.1,(State.equal p eq).2.2.1,State.clock,State.clock,
      State.cost,State.cost,if_neg r,if_pos eq]
    omega
  have e : edge ((adjusted s 2).next p).r+↑((adjusted s 2).next p).time-1=
      edge (s.r+1)+↑s.time+3863 := by
    rw [(a.valid.positive p z).2.2.1,State.clock,State.cost,if_neg z]
    simp only [adjusted,State.time]
    omega
  dsimp only at u v ⊢
  rw [d,←run_add,State.cost,State.cost,if_neg r,if_neg r,if_pos eq,
    (State.equal p eq).2.2.2.1,m] at u
  rw [e,State.cost,if_neg z,if_neg z,show (adjusted s 2).gap=2 by
    simp [adjusted,State.gap];omega] at v
  exact ⟨u,v⟩

end Rule30.HeadEquity
