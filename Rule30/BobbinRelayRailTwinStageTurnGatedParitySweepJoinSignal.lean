import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinContact

/-!
An arbitrary real release split still leads to that precise physical control and local enable.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- After the mark, take the actual receiver at release as the initial
tape. The protected part of the walk obeys the same cone bound. -/
theorem sample {x : Row} {r w q d : Nat} (l : ray w-1≤q) (e : d≤5) :
    layer x (date (endAt r) w+d) q=steps (layer x (start r)) (49+(w+d)) q := by
  rw [show date (endAt r) w+d=start r+(49+(w+d)) by unfold date endAt;omega]
  exact cone _ _ _ _ (by unfold ray at l;omega)

variable {x : Row} {p : Bool} {r q w i v j : Nat}

theorem same (g : Split (layer x (start r)) (cycle p.toNat) q)
    (e : ray v+j<q) (b : j<5) :
    window x (date (endAt r) v) (position (site (endAt r) (Head.front p)) p v) j=
      (key p (bounded v).val).testBit j := by
  rw [snapshot _ _ _ _ j b]
  have u := sample (q:=ray v+j) (w:=v) (d:=0) (x:=x) (r:=r) (by omega) (by decide)
  rw [Nat.add_zero,Nat.add_zero] at u
  rw [u,(g.steps (49+v)).same _ e]
  exact pattern p v j b

theorem found (g : Split (layer x (start r)) (cycle p.toNat) (ray w+i))
    (l : i<5) : Alarm x (endAt r) (site (endAt r) (Head.front p)) p w i := by
  constructor
  · intro v e
    apply stays
    intro j f
    exact same g (by unfold ray;omega) f
  apply selects _ _ _ l
  · intro j f
    exact same g (by omega) (by omega)
  rw [snapshot _ _ _ _ i l]
  have z := sample (q:=ray w+i) (w:=w) (d:=0) (x:=x) (r:=r) (by omega) (by decide)
  rw [Nat.add_zero,Nat.add_zero] at z
  rw [z]
  change _≠(key p (min w 10)).testBit i
  rw [←pattern _ _ _ l]
  exact (g.steps (49+w)).head

theorem caught (g : Split (layer x (start r)) (cycle p.toNat) (ray w+i))
    (l : i<5) :
    Caught x (endAt r) (site (endAt r) (Head.front p)) p w i := by
  refine ⟨found g l,?_⟩
  rw [alignedAt]
  let q := ray w+i
  let t := date (endAt r) w
  let read (d : Nat) := Rule30.run x (t+d) (site t q+↑d+1)
  have sameAt (d : Nat) (b : d≤5) : read d=clock p (w+d) (q-1) := by
    have a := sample (q:=q-1) (w:=w) (d:=d) (x:=x) (r:=r) (by unfold q;omega) b
    have c : q≥1 := by unfold q ray;omega
    unfold read
    rw [show site t q+↑d+1=site (t+d) (q-1) by unfold site;omega]
    exact a.trans ((g.steps (49+(w+d))).same (q-1) (by unfold q ray;omega))
  obtain ⟨e,a,b⟩ := opens p w i l
  obtain ⟨d,f,u,v⟩ := Contrast.earliest read 5 ⟨e,a,(sameAt e a).trans b⟩
  refine ⟨d,f,firing v u,?_⟩
  rw [show site (date (endAt r) w) (ray w+i)+↑d=
      site (date (endAt r) w+d) (ray w+i) by unfold site;omega]
  change layer x (date (endAt r) w+d) (ray w+i)≠_
  rw [sample (by omega) f]
  exact (g.steps (49+(w+d))).head

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
