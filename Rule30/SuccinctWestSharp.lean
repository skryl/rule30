import Rule30.SuccinctWestCut

/-! The last of the seventeen protected input sites is necessary.
The two launches differ only at site 16. The difference reaches
the last gate pin at tick 40, exactly on the sampling schedule. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Command
set_option Elab.async false
set_option maxHeartbeats 280000
set_option maxRecDepth 10000

def edgeRow := pattern 4 0
def changed : Row := fun i => if i=16 then !edgeRow i else edgeRow i

theorem sample (x : Row) (t : Nat) (i : Int) :
    run x t i=(evolve (word x (i-↑t) (2*t+1)) t).testBit 0 := by
  have h := clock x _ _ _ (fun j l => takeWord x (i-↑t) (2*t+1) j l) t 0 (by omega)
  rw [show i-↑t+↑(0:Nat)+↑t=i by omega] at h
  exact h.symm

attribute [local irreducible] Rule30.run

theorem necessity :
    Drifts edgeRow ∧ carries edgeRow ⟨1,false⟩ ∧
    (∀i : Int,i≠16 → changed i=edgeRow i) ∧ changed 16≠edgeRow 16 ∧
    run edgeRow 40 2=false ∧ run changed 40 2=true := by
  refine ⟨actual 4 0,?_,fun i h => if_neg h,?_,?_,?_⟩
  · unfold carries
    decide +kernel
  · simp [changed]
  · rw [sample];decide +kernel
  · rw [sample];decide +kernel

theorem sharp (n : Nat) :
    (∀x y : Row,∀c : Op,Drifts x → carries x c → (∀i<↑n,y i=x i) →
      ∀k : Nat,run y (8*k) (7-↑k)=run x (8*k) (7-↑k)) ↔ 17≤n := by
  constructor
  · intro p
    by_cases h : 17≤n
    · exact h
    obtain ⟨a,b,r,_,e,f⟩ := necessity
    have g := p edgeRow changed ⟨1,false⟩ a b (fun i l => r i (by omega)) 5
    change run changed 40 2=run edgeRow 40 2 at g
    rw [f,e] at g
    contradiction
  intro h x y c d v e k
  have g := window d v (fun i l => e i (by omega)) (8*k) 7 (by decide)
  rw [show 8*k/8=k by omega] at g
  exact g

end Rule30.Succinct.West.Wave
