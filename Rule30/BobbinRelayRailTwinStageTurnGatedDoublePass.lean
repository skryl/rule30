import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleHold
import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleSource
import Rule30.BobbinRelayRailTwinStageTurnGatedDoublePath
import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleRear

/-!
A rear predicate becomes a front control on the same cut where both
magnitudes are still available. Nineteen further pulses recover the
original front count and the complete initial command stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x s : Tape} {n i j k r : Nat} {a b : Bool} {f : Program}

namespace Loaded

theorem crossing (p : Loaded x n i j a s) :
    Pair (steps x 28) (n+407) (lead (j != 0)) (marker (j != 0)) (i+19) (j+4) ∧
    drop (steps x 28) (n+407)=s := by
  have u := runs p.ends.back p.fixed
  obtain ⟨w,t⟩ := ready u p.supply
  have f := active p.size (enter p.size p.ends p.fixed) (combine p.fixed w)
  have r := preserve u w
  have h : trace (steps x 28) (n+407) 4=pulse.take 4 :=
    (At.take (a:=pulse.take 4) (b:=pulse.drop 4++train pulse (marker (j != 0)) (j+3)) r).1
  exact ⟨⟨⟨rfl,h,f.train,f.mark⟩,r⟩,t⟩

theorem both (p : Loaded x n i j a (stock f 0)) :
    Pair (steps x 313) (n+407) (lead (j != 0)) (marker (j != 0)) i (j+23) ∧
    Placed (steps x 313) (n+407) (Rear.value i j) f := by
  obtain ⟨q,t⟩ := p.crossing
  obtain ⟨u,z⟩ := later q
  rw [show steps x 313=steps (steps x 28) 285 from steps_add _ 28 285]
  exact ⟨u,by omega,u.forward,z.restore t⟩

theorem physical (p : Loaded x n i j a (stock f 0))
    (l : Legal (Rear.value i j) f k) :
    Seen x (313+1365*k) (n+407+1958*k) (stateAt (Rear.value i j) f k) := by
  obtain ⟨u,v⟩ := p.both.2.read l
  constructor
  · intro r h
    rw [Nat.add_assoc 313,steps_add]
    exact u r h
  rw [Nat.add_assoc 313,Nat.add_assoc 313,steps_add]
  exact v

theorem contactAt (p : Loaded x n i j a s) :
    config x n 279=(j != 0) ∧ config x n 278=false ∧
    Rule30.run (config x n) 1 278=(j==0) := by
  obtain ⟨u,v,w⟩ := contact (runs p.ends.back p.fixed) p.supply
  rw [translate]
  rw [←run_eq] at w
  dsimp only [atTime,Cascade.frame] at w
  refine ⟨?_,?_,?_⟩
  · rw [config,RingScan.row,if_neg (by omega),
      show (-(279-↑(n+407 : Nat)):Int).toNat=n+128 by omega,u]
  · rw [config,RingScan.row,if_neg (by omega),
      show (-(278-↑(n+407 : Nat)):Int).toNat=n+129 by omega,v]
  apply Eq.trans _ w
  congr 1 <;> omega

theorem common (p : Loaded x n i j a (stock f 0)) (k r : Nat) :
    config x n (-↑(1958*k+r : Nat))=Repeat.unscan phase (stock f k) r := by
  obtain ⟨q,t⟩ := p.crossing
  obtain ⟨u,d⟩ := (later q).2.all t k
  have e : trace (steps x 28) (n+407+1958*k) 28=phase := u.earlier
  rw [config,RingScan.row,if_neg (by omega),
    show (-(-↑(1958*k+r : Nat)-↑(n+407 : Nat)):Int).toNat=n+407+1958*k+r by omega,
    ←d,Repeat.before,e,Repeat.unpacked]
  rfl

theorem periodic (p : Loaded x n i j a (stock f 0)) {m l : Nat}
    (same : ∀r,f (m+l+r)=f (m+r)) (r : Nat) :
    config x n (-↑(1958*(m+l)+r : Nat))=config x n (-↑(1958*m+r : Nat)) := by
  have t : stock f (m+l)=stock f m := by
    funext k
    rw [stock,stock,same]
  rw [p.common,p.common,t]

theorem east (x : Tape) (n : Nat) (r : Int) (l : ↑(n+407 : Nat)<r) :
    config x n r=false := by
  rw [config,RingScan.row,if_pos (by omega)]

end Loaded

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
