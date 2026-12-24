import Rule30.BobbinRelayRailTwinStageTurnGatedParityWritePair

/-!
A finite bound on a differing, causally effective update following the pulse count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {a b q : Nat}

def Separated (x y : Row) (a b q : Nat) :=
  ∀r≤length q+4,layer x (a+r) q≠layer y (b+r) q ∧
    layer x (a+r) (q-1)=layer y (b+r) (q-1)

theorem selected (l : 1≤q)
    (g : ∀r≤4,layer x (a+r) q≠layer y (b+r) q ∧
      layer x (a+r) (q-1)=layer y (b+r) (q-1))
    (u : layer x a (q-1)=false) :
    ∃r≤4,Choice x y (a+r) (b+r) q := by
  have w : layer y b (q-1)=false := (g 0 (by decide)).2.symm.trans u
  have e (r : Nat) (k : r≤4) : field x a q r 1≠field y b q r 1 := by
    rw [field,field,Nat.sub_add_cancel l]
    exact (g r k).1
  obtain ⟨r,d,t⟩ := localWrite (regular x a q) (regular y b q) e u w
  refine ⟨r,d,?_⟩
  have p := g r d
  simp only [Hit,field,show q-1+2=q+1 by omega,show q-1+3=q+2 by omega,
    ←Nat.add_assoc] at t
  rcases t with h|h
  · exact firstWrite l p.1 p.2 h.1 h.2
  exact secondWrite p.1 h.2 h.1.1 h.1.2

theorem via (l : 123≤q) (e : Separated x y a b q)
    (g : layer x a 116≠layer x a 117) :
    ∃r≤length q+4,Choice x y (a+r) (b+r) q := by
  obtain ⟨i,k,h⟩ := opening l g
  have v (r : Nat) (p : r≤4) := e (i+r) (by omega)
  simp only [←Nat.add_assoc] at v
  obtain ⟨r,d,z⟩ := selected (by omega) v h
  refine ⟨i+r,by omega,?_⟩
  rw [←Nat.add_assoc,←Nat.add_assoc]
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
