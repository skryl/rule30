import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkMeet

/-!
The first mismatch wins before the guide. Exact contact wins on a tie, including a tie within one group.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {w i u j q v r : Nat} {p : Bool}

theorem skipped (h : Base x) (b : Contrast.Live x r)
    (g : Split (cycle r) (cycle p.toNat) q)
    (l : i<5) (e : sight w<endAt r) (a : v<w) (z : ray v+4<q) :
    answer (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p v=none := by
  rw [answer,contact h l e,if_neg (by omega)]
  have t : test (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p v=none := by
    apply stays
    intro k d
    exact unchanged b g d (by unfold ray;omega) (by omega)
  rw [t]
  rfl

theorem paid (h : Base x) (b : Contrast.Live x r)
    (g : Split (cycle r) (cycle p.toNat) (ray u+j))
    (l : i<5) (e : sight w<endAt r) (a : j<5) (z : ray u+j<ray w+i) :
    Reports (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p u false := by
  have d : u≤w := by unfold ray at z;omega
  constructor
  · intro v y
    exact skipped h b g l e (by omega) (by unfold ray;omega)
  rw [answer,contact h l e]
  have t : test (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p u=some j := by
    apply selects _ _ _ a
    · intro k f
      exact unchanged b g (by omega) (by omega) (by omega)
    rw [copied a z,snapshot _ _ _ _ _ a]
    have s := Sweep.sample (w:=u) (d:=0) (q:=ray u+j) b (by omega) (by decide)
    rw [Nat.add_zero,Nat.add_zero] at s
    rw [s]
    change _≠(key p (min u 10)).testBit j
    rw [←pattern _ _ _ a]
    exact (g.steps _).head
  rw [t]
  split
  · next t =>
      subst u
      rw [decideAt,show decide (i≤j)=false by exact decide_eq_false (by omega)]
  rfl

theorem blank (h : Base x) (b : Contrast.Live x r)
    (g : Split (cycle r) (cycle p.toNat) q)
    (l : i<5) (e : sight w<endAt r) (z : ray w+i≤q) :
    Reports (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p w true := by
  constructor
  · intro v y
    exact skipped h b g l e y (by unfold ray at *;omega)
  rw [answer,contact h l e,if_pos rfl]
  cases t : test (change x (ray w+i)) (endAt r) (site (endAt r) (Head.front p)) p w with
  | none => rfl
  | some j =>
    have a : i≤j := after (f:=Sweep.window (change x (ray w+i)) (date (endAt r) w)
      (position (site (endAt r) (Head.front p)) p w)) (y:=(key p (bounded w).val).testBit)
        (fun k d => unchanged b g (by omega) (by omega) (by omega)) t
    rw [decideAt,decide_eq_true a]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
