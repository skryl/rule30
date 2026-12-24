import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainRead

/-!
Exact debit and guard dates on fixed periodic backgrounds for arbitrary
input squares, plus the compact two-stage pair from the direct replay.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

variable {n B i j r k N : Nat} {f : Tape → Tape}

def tick (B k r : Nat) := 808+15*B+2715*k+14865*r
def site (B k r : Nat) := (tick B k r:Int)-712+21796*↑(k-r : Nat)
def initial (N i j k : Nat) :=
  row (Reread.exactTape N i j) (Reread.sizeAt N i j) k

theorem physical (y : Row) (B : Nat) (u : r≤k) :
    debitAt y B k r=Rule30.run y (tick B k r) (site B k r) ∧
    guardAt y B k r=Rule30.run y (tick B k r+16) (site B k r+15) ∧
    control y k r=Rule30.run y (2715*(k-r)) (279+24511*↑(k-r : Nat)) := by
  unfold debitAt guardAt control see site tick base
  refine ⟨?_,?_,?_⟩ <;> dsimp <;> congr 1 <;> omega

theorem square (u : i≤N) (v : j≤N) :
    Supports (Reread.exactTape N i j) (Reread.sizeAt N i j) (Reread.bias N) i j :=
  Reread.square u v

theorem shared (u : i≤N) (v : j≤N) (k : Nat) :
    let y := initial N i j k
    let B := Reread.bias N
    (∀m d,y (-↑(1543+1687*m+d : Nat))=Repeat.unscan Double.phase material d) ∧
    (∀z>↑(Reread.budget N+21796*k : Nat),y z=false) ∧
    (∀r≤k,
      let c := credit (value i j r) (j-r)
      control y k r=(j-r != 0) ∧
      (∀z≤c,countAt y B k r z=(z != c)) ∧
      markAt y B k r c=(j-r != 0) ∧
      (min j (r+1)≤i → guardAt y B k r=(i-min j (r+1)==0))) ∧
    ((∃r≤k,Rule30.run y (tick B k r) (site B k r)=false) ↔ i<j ∧ i≤k) := by
  have p := square u v
  refine ⟨periodic p k,?_,fun r t =>
    ⟨sign p t,(counts p t).1,(counts p t).2,changed p t⟩,?_⟩
  · intro z h
    have w := (Reread.sized u v).1
    rw [initial,row,Double.config,RingScan.row,if_pos (by unfold stop;omega)]
  dsimp only [initial]
  rw [←compare p k]
  exact exists_congr (fun r => and_congr_right fun t => by rw [(physical _ _ t).1])

/-- The source comparison can use one schedule on the entire input square. -/
theorem less (u : i≤N) (v : j≤N) :
    (∃r≤N,Rule30.run (initial N i j N) (tick (Reread.bias N) N r)
      (site (Reread.bias N) N r)=false) ↔ i<j := by
  rw [(shared u v N).2.2.2,and_iff_left u]

def pairRow (b : Bool) (k : Nat) :=
  row (Reread.tape false b 1 0 31) (Reread.depthAt 1 0) k

theorem compact (b : Bool) :
    Supports (Reread.tape false b 1 0 31) (Reread.depthAt 1 0) 786 1
      (if b then 2 else 1) := by
  intro s
  have t := Reread.prepared false b 1 0 31 (by cases b <;> decide) s
  cases b <;> exact t

theorem two (b : Bool) :
    let y := pairRow b 1
    Rule30.run y 15313 36397=true ∧ Rule30.run y 15329 36412=true ∧
    (Rule30.run y 30178 29466=false ↔ b=true) := by
  have p := compact b
  have a := decision p (k:=1) (r:=0) (by decide) (by cases b <;> decide)
  have c := changed p (k:=1) (r:=0) (by decide) (by cases b <;> decide)
  have d := decision p (k:=1) (r:=1) (by decide) (by cases b <;> decide)
  have h := physical (pairRow b 1) 786 (k:=1) (r:=0) (by decide)
  have l := physical (pairRow b 1) 786 (k:=1) (r:=1) (by decide)
  change debitAt (pairRow b 1) 786 1 0=false ↔ _ at a
  change guardAt (pairRow b 1) 786 1 0=_ at c
  change debitAt (pairRow b 1) 786 1 1=false ↔ _ at d
  rw [h.1] at a
  rw [h.2.1] at c
  rw [l.1] at d
  refine ⟨Bool.ne_false_iff.mp (fun g => (by decide : (0:Nat)≠1) (a.mp g).1),?_,?_⟩
  · cases b <;> exact c
  cases b
  · exact d.trans (by decide)
  exact d.trans (by decide)

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
