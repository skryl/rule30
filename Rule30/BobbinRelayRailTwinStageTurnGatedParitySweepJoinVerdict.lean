import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinSplit

/-!
Physical action and a pure geometric readout. No test observes either head's state.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- After their first common start, the two heads meet again exactly
on a hit. Starting one tick after the local scan decision, they agree
on every tick of a hit and no tick of a miss. -/
def Outcome (x : Row) (p c : Bool) (hit : Prop) :=
  (Contact x ↔ hit) ∧
  ∃t,Head.Front x (-951) t p c ∧
    Return x t (cursor x t) (Head.waitTicks p c) ∧
    ∃w i,i<5 ∧ Caught x t (cursor x t) p w i ∧
      ∀s,date t w<s → ((reader x s).1=(pilot x s).1 ↔ hit)

theorem outcome {x : Row} {r q F : Nat} {p c : Bool} {hit : Prop}
    (b : Clear x (endAt r) F)
    (u : Head.Front x (-951) (endAt r) p c)
    (z : cursor x (endAt r)=site (endAt r) (Head.front p))
    (v : Return x (endAt r) (cursor x (endAt r)) (Head.waitTicks p c))
    (k : 123≤q) (l : q≤F) (e : q=F ↔ hit)
    (g : Split (layer x (start r)) (cycle p.toNat) q) :
    Outcome x p c hit := by
  let w := block q
  let i := (q-123)%5
  have a : i<5 := by unfold i;omega
  have d : ray w+i=q := by unfold ray w i block;omega
  rw [←d] at g
  have c0 := caught g a
  rw [←z] at c0
  have j := verdict b u z c0.1 (Nat.le_trans (Nat.le_of_eq d) l)
  rw [d,e] at j
  refine ⟨j,endAt r,u,v,w,i,a,c0,?_⟩
  intro s f
  exact ⟨fun t => j.mp ⟨s,by omega,t⟩,fun t => join b u z c0.1 (d.trans (e.mpr t)) f⟩

theorem launchTest {n a i j : Nat} (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (l : a<n)
    (gap : (i-Rear.cost j)%2^a=0 → (i-Rear.cost j)%2^(a+1)=0) (c : Bool) :
    Outcome (seedAt n i j a c) (j != 0) c ((i-Rear.cost j)%2^a=0) := by
  have u : 2*i<2^(n+1) := by rw [Nat.pow_succ];omega
  have v : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have k : 123≤tap (a+1) := deep (by omega)
  have o : Contrast.Starts (seedAt n i j a c) (Sweep.total n i j) c :=
    starts (legal u) (legal v) c k
  unfold Contrast.Starts at o
  rw [Sweep.low] at o
  obtain ⟨q,d,y,e,s⟩ := release f g h l gap c
  have j0 := separated (legal u) (legal v) c k (soon i j (Nat.le_of_lt l))
  exact outcome j0 o.1 o.2.1 o.2.2 d y e s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
