import Rule30.DoubleRelayBadgeSuffix

/-! The two contacts have separate roles. The written storage bit
selects between labels one and two. The earlier occupancy bit selects
between labels zero and two. Both preserve every following command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {p : Mealy.Program} {s r : Nat → State} {k : Nat} {v : Bool}

theorem switchView (h : Execution p s) (b : Execution (tail p k) r)
    (l : s k=pending v) (u : r 0=pending (!v)) :
    FiveRead.View (FiveRead.read (change p (s 0) k)) (data p (spliceState s r k)) := by
  apply cut h b
  · intro t a
    rw [change,Relay.splice,if_pos (by unfold Serial.writeTime;omega)]
  · intro t a
    rw [change,Relay.splice,if_neg (by omega),Relay.splice,if_neg (by omega),Nat.sub_self,run]
  have a := h.written k
  rw [l,code,pendingAt] at a
  rw [change,Relay.splice,if_neg (by omega),Nat.sub_self,run,u,code,pendingAt]
  exact a.switch

namespace Book

variable {pg pg' : CTS.Program} {c : Book pg} {d : Book pg'} {x y : State} {j : Nat}

def Changed (a : Nat → Row) (c : Book pg) (x : State) (k : Nat)
    (d : Book pg') (y : State) (j : Nat) :=
  ∀ b t, report b (FiveRead.read a) t ↔
    ∃ i,t=Mealy.date i ∧
      (if i<k then (c.source x i).tape else (d.source y (j+(i-k))).tape).head?=b

theorem rejoin {a : Nat → Row} (same : tail c.program k=tail d.program j)
    (h : FiveRead.View (FiveRead.read a)
      (data c.program (spliceState (c.state x) (rest (d.state y) j) k))) :
    Changed a c x k d y j := by
  intro b t
  rw [Badge.events h]
  apply exists_congr
  intro i
  by_cases l : i<k
  · rw [spliceState,if_pos l,if_pos l,c.heads,(c.tracks _ _).1]
  have e := congrFun same (i-k)
  rw [tail,tail,Nat.add_sub_of_le (by omega)] at e
  rw [spliceState,if_neg l,if_neg l,rest,e,d.heads,(d.tracks _ _).1]

theorem selectBit (same : tail c.program k=tail d.program j)
    (l : c.state x k=pending v) (u : d.state y j=pending (!v)) :
    Changed (change c.program x k) c x k d y j := by
  have b := (d.execute y).tail j
  rw [←same] at b
  refine rejoin (x:=x) (y:=y) same ?_
  have t := switchView (s:=c.state x) (r:=rest (d.state y) j) (v:=v)
    (c.execute x) b l (by simpa only [rest,Nat.add_zero] using u)
  exact t

theorem selectOccupancy (same : tail c.program k=tail d.program j)
    (l : c.state x k=occupied v) (u : d.state y j=occupied (!v)) :
    Changed (spliceAt (c.input x) k) c x k d y j := by
  have b := (d.execute y).tail j
  rw [←same] at b
  refine rejoin (x:=x) (y:=y) same ?_
  have t := rawChange (s:=c.state x) (r:=rest (d.state y) j) (v:=v)
    (c.execute x) b l (by simpa only [rest,Nat.add_zero] using u)
  exact t

end Book

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
