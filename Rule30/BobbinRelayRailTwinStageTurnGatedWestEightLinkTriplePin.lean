import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleSelect

/-! When the product is high, the next operation really is
sensitive to the contact alone with its seven neighbors fixed.
This is a statement about the Boolean gate, without an intervention.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def Sensitive (b : Nat) :=
  b.testBit 0=true → ∀q z : Bool,call (nextOp z) (b/2*2+q.toNat)=((!q) ^^ z)

theorem checkPin : ∀(e : Bool) (i : Fin 256),
    after.testBit i.val=true → Sensitive (stage e i.val) := by
  unfold Sensitive
  decide +kernel

theorem response {x : Row} {o : Int} {w : Nat} {u v e : Bool}
    (h : Strip x o 38 (raw u v e)) (a : East x o w) :
    Sensitive (word (Rule30.run x 33) (o-5) 8) := by
  obtain ⟨p,q,r,s⟩ := checks u v e
  obtain ⟨j,k,l,m⟩ := heads u v e
  have b := reduced (m:=29) h p
  have c := reduced (m:=20) b q
  have d := reduced (m:=11) c r
  have g := load d m (load c l (load b k (load h j a)))
  have f := joinStep (reduced (m:=2) d s)
  rw [strip g] at f
  have t := checkPin e ⟨transfer (last true) (right w u v)%256,by omega⟩ (filter w u v)
  dsimp only [right,left] at t
  rw [←f] at t
  simp only [←Rule30.run_add] at t
  rw [show o-1-1-1-1-1=o-5 by omega] at t
  exact t

theorem sensitive (d w : Nat) (q z : Bool) :
    let b := stored d true true true w%256
    call (nextOp z) (b/2*2+q.toNat)=((!q) ^^ z) := by
  have h := response (data d true true true w)
    (control d true true true w (distance d-1) 1 (by unfold distance;omega)).2
  rw [←Rule30.run_add,show 8*(distance d-1)+33=date d by unfold date distance;omega,
    show -↑(distance d-1:Nat)-(5:Int)=site d by unfold site distance;omega] at h
  have a : East (Rule30.run (board d true true true w) (date d)) (site d)
      (stored d true true true w) := by
    intro i
    rw [←retained d true true true w [] _ _ (by rw [diagonal];omega)]
    exact register d true true true w [] i
  rw [strip a] at h
  exact h (by rw [Logic.low _ _ (by decide),product];rfl) q z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
