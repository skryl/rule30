import Rule30.BobbinRelayRailTwinStageTurnGatedRearSource

/-!
The front magnitude and the rear predicate enter a common command
stream. Use the 22-period displacement as the first read time. The
logical count has no reserve and the same command applies at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

def value (i j : Nat) : Value := ⟨i,j != 0⟩

def config (x : Tape) (n : Nat) : Row := fun z => row x (z-↑(n+467 : Nat))

def test (y : Row) (k : Nat) :=
  Rule30.run y (1704+1365*k) (-253-593*↑k)

theorem translate (x : Tape) (n t : Nat) (p : Int) :
    Rule30.run (config x n) t p=Rule30.run (row x) t (p-↑(n+467 : Nat)) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show p-1-↑(n+467 : Nat)=p-↑(n+467 : Nat)-1 by omega,
      show p+1-↑(n+467 : Nat)=p-↑(n+467 : Nat)+1 by omega]

variable {x : Tape} {n i j k : Nat} {a : Bool} {f : Program}

namespace Loaded

theorem loop (p : Loaded x n i j a (stock f 0)) (l : Legal (value i j) f k) :
    let v := stateAt (value i j) f k
    let m := n+467+1958*k
    Primed (steps x 24) m pulse (15*(22+91*k+v.i)) (lead v.b) ∧
    drop (steps x 24) m=stock f k := by
  induction k with
  | zero =>
    dsimp only [stateAt,value]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.add_comm 22 i]
    exact transfer p.size p.ends p.fixed p.supply
  | succ k ih =>
    obtain ⟨h,d⟩ := ih (fun r v => l r (by omega))
    have e := renew (by omega) h (d.trans (expose f k)) (l k (by omega))
    dsimp only [stateAt]
    rw [Nat.mul_succ 1958,Nat.mul_succ 91,←Nat.add_assoc,←Nat.add_assoc 22]
    exact e

theorem read (p : Loaded x n i j a (stock f 0)) (l : Legal (value i j) f k) :
    Seen x (354+1365*k) (n+467+1958*k) (stateAt (value i j) f k) := by
  obtain ⟨r,m⟩ := sample (by omega) (p.loop l).1
  rw [show 354+1365*k=24+15*(22+91*k) by omega]
  constructor
  · intro u h
    rw [Nat.add_assoc 24,steps_add]
    exact r u h
  rw [Nat.add_assoc 24,Nat.add_assoc 24,steps_add]
  exact m

theorem disabled (p : Loaded x n i j a (stock f 0)) (l : Legal (value i j) f k) :
    test (config x n) k=false ↔ ¬(stateAt (value i j) f k).enabled (f k) := by
  obtain ⟨h,d⟩ := p.loop l
  have e := debit (by omega) h (d.trans (expose f k))
  rw [←steps_add,←run_eq] at e
  rw [test,translate]
  dsimp only [atTime,Cascade.frame] at e
  rw [Int.zero_add,show 24+(15*(22+91*k)+1350)=1704+1365*k by omega] at e
  rw [show -253-593*↑k-↑(n+467 : Nat)=
    (↑(1704+1365*k : Nat)-↑(n+467+1958*k+1957 : Nat) : Int) by omega]
  exact e

theorem legal (p : Loaded x n i j a (stock f 0)) :
    Legal (value i j) f k ↔ ∀r<k,test (config x n) r=true := by
  constructor
  · intro l r h
    have e := p.disabled (k:=r) (fun u v => l u (by omega))
    cases g : test (config x n) r
    · exact (e.mp g (l r h)).elim
    rfl
  intro h r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro g
    have e := p.disabled (k:=r) (fun u v => ih u v (by omega))
    exact Classical.byContradiction (fun d => Bool.false_ne_true ((e.mpr d).symm.trans (h r g)))

theorem first (p : Loaded x n i j a (stock f 0)) :
    ((∀r<k, test (config x n) r=true) ∧ test (config x n) k=false) ↔
      Legal (value i j) f k ∧ ¬(stateAt (value i j) f k).enabled (f k) := by
  rw [←p.legal]
  exact and_congr_right (p.disabled (k:=k))

theorem pinsAt (p : Loaded x n i j a (stock f 0)) :
    config x n 377=(j != 0) ∧ Rule30.run (config x n) 1 377=(j != 0) ∧
    Rule30.run (config x n) 1 376=(j==0) := by
  obtain ⟨u,v,w⟩ := pins p.ends p.fixed p.supply
  rw [translate,translate]
  rw [←run_eq] at v w
  dsimp only [atTime,Cascade.frame] at v w
  rw [config,RingScan.row,if_neg (by omega),
    show (-(377-↑(n+467 : Nat)):Int).toNat=n+90 by omega,u]
  refine ⟨rfl,?_,?_⟩
  · apply Eq.trans _ v
    congr 1 <;> omega
  apply Eq.trans _ w
  congr 1 <;> omega

end Loaded

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
