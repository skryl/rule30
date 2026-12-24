import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateMachine

/-!
The primary word can be arbitrarily long. It cannot alter even the companion guide's acquisition step.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {w i v s : Nat}

theorem pilotStep (h : Through x (change y (ray w+i)) (ray w+i))
    (b : Base y) (l : i<5) (e : v≤w) :
    steer (.search (age (sight v))) (Mark.field x v)=
      steer (.search (age (sight v))) (Mark.field (change y (ray w+i)) v) := by
  have q (j : Nat) (u : ray v+j<ray w+i) (g : j<5) :
      Mark.field x v j=(code (min v 10)).testBit j := by
    rw [view _ _ _ g,h.ray _ _ (by omega),lower _ _ u,prelude b _ _ g]
  rw [search,search]
  by_cases d : v=w
  · subst v
    have a : choose (code (min w 10)).testBit (Mark.field x w)=some i := by
      apply hit l
      · exact fun j z => q j (by omega) (by omega)
      rw [view _ _ _ l,h.ray _ _ (Nat.le_refl _),differs,prelude b _ _ l]
      cases (code (min w 10)).testBit i <;> decide
    rw [a,take b w l]
  have t : ray v+4<ray w+i := by unfold ray;omega
  have a : choose (code (min v 10)).testBit (Mark.field x v)=none :=
    noHit (fun j z => q j (by omega) z)
  rw [a,prior b v t]

theorem guideSame (h : Through x (change y (ray w+i)) (ray w+i))
    (b : Base y) (l : i<5) (s : Nat) :
    guide x s=guide (change y (ray w+i)) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    by_cases d : s+1≤16
    · rw [atLaunch _ _ d,atLaunch _ _ d]
    rw [guide,guide,ih]
    by_cases z : sight w<s
    · rw [Mark.follow b l z];rfl
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤s by omega)
    have e : v≤w := by unfold sight at z;omega
    have q := arriving b (by unfold ray;omega : ray v≤ray w+i)
    unfold sight at q
    rw [q]
    have p := pilotStep h b l e
    unfold Mark.field shift sight at p
    dsimp only [shift]
    rw [p]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
