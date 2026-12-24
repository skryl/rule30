import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallReturn

/-! Run the same scans over any field of cells. The bounded code, index and output are read only through their first low. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Tag.Return.Needle
open Flow.Paths (Point tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i k j t m n : Nat} {x : Row}

def sense (f : Point → Bool) (G d k j t m n : Nat) :=
  let a := action d j
  let r := k%d
  let b := offset G d a r
  First (fun e => f (test G e)) k ∧
    (j≤G ∧ First (fun e => f (code G k e)) j) ∧
    chase G d a b k t=needle G d a b m ∧
    First (fun e => f (output G d a r m e)) n

def ring (f : Point → Bool) (G : Nat) :=
  ∃k, First (fun e => f (test G e)) k ∧ f (code G k 1)=false

theorem notice (h : Fits M G) (f : Live x M G i) :
    First (fun e => sample M G i (test G e)) k ↔ k=i := by
  exact earliest fun _ l => (indexMatches h f l).trans (index h f l)

theorem call (h : Fits M G) (f : Live x M G i) :
    j≤G ∧ First (fun e => sample M G i (code G i e)) j ↔ j=opcode M i+1 := by
  rw [earliest (i:=opcode M i+1)
    (fun _ l => (commandMatches h f l).trans (instruction h f l))]
  have := (bounded h i).2.1
  omega

theorem sameScan (h : Fits M G) (f : Live x M G i) :
    sense (sample M G i) G M.d k j t m n ↔ Scan x G M.d k j t m n := by
  dsimp only [sense]
  rw [steering h f,notice h f]
  by_cases e : k=i
  · subst k
    rw [call h f]
    by_cases c : j=opcode M i+1
    · subst j
      rw [(order M i).1,hit (positive h) M.pos (bounded h i).2.2]
      by_cases u : m=i
      · subst m
        rw [earliest (i:=M.next i) (fun _ l => (resultMatches h f l).trans (value h f l))]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [u,Ne.symm u]
    simp [c]
  simp [e]

theorem sameAlarm (h : Fits M G) (f : Live x M G i) :
    ring (sample M G i) G ↔ alarm x G := by
  simp only [ring,alarm,notice h f,found h f,exists_eq_left,
    commandMatches h f (j:=1) (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
