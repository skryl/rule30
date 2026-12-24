import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankAgree

/-!
The original edge-tracking path stays east of the modified region up to and including the terminal packet.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {n d r N i j : Nat} {x : Tape} {c : Bool}

theorem carryTail (g : d≤28) (h : tail (layer (Double.config x n) r) 51 (odd r)) :
    tail (layer (Double.config x n) (r+d)) 107 (odd (r+d)) := by
  rw [layerEq] at h
  rw [layerEq,steps_add,Repeat.before _ _ d,Head.odd_add]
  have w := far h (trace (steps (steps x r) d) (n+1315) d)
  rw [size] at w
  exact fun i l => w i (by omega)

theorem marker (u : i≤N) (v : j≤N) (c : Bool) (e : r≤pulses N i j) :
    layer (Recovery.initial N i j c) (start r)=strip (odd r) := by
  obtain ⟨h,z⟩ := (Recovery.ready u v c).across
  have t := shrink h.forward.train (s:=r) e
  rw [Recovery.initial,layerEq,start,steps_add,Repeat.before _ _ (15*r),t,z,cycles]

theorem margin (u : i≤N) (v : j≤N) (c : Bool) (e : r≤start (pulses N i j)+28) :
    tail (layer (Recovery.initial N i j c) r) 107 (odd r) := by
  by_cases l : r≤28
  · have h : tail (layer (Recovery.initial N i j c) 0) 51 (odd 0) := by
      intro i g
      exact ((Recovery.exteriors (Recovery.ready u v c)).2.1 i).trans
        (outside _ false _ g)
    rw [←Nat.zero_add r]
    exact carryTail l h
  let b := min ((r-28)/15) (pulses N i j)
  have f : b≤pulses N i j := Nat.min_le_right _ _
  have g : start b≤r ∧ r≤start b+28 := by unfold b start;unfold start at e;omega
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le g.1
  rw [h]
  apply carryTail (by omega)
  change tail (layer (Recovery.initial N i j c) (start b)) 51 _
  rw [marker u v c f,show odd (start b)=odd b by
    unfold start odd;rw [show (28+15*b)%2=b%2 by omega]]
  exact outside _ _

theorem near {y : Row} {t : Nat} {z : Int} (w : tail (layer y t) 107 (odd t))
    (e : Head.Edge (Rule30.run y t) z) : ↑t-1015≤z := by
  apply Int.le_of_not_gt
  intro l
  apply e.2.2
  have a (i : Int) (h : i≤↑t-1015) :
      Rule30.run y t i=decide (i%2=0) := by
    let q := ((↑t:Int)-908-i).toNat
    have d : i=site t q := by unfold q site;omega
    rw [d]
    change layer y t q=_
    rw [w _ (by unfold q;omega),stripe]
    apply decide_eq_decide.mpr
    unfold odd site
    by_cases v : t%2=1 <;> simp [v] <;> omega
  have k := e.1
  rw [a _ (by omega),a _ (by omega),k,show (z+1)%2=0 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
