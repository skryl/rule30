import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleStep

/-! Each run of 32 pieces delays the physical meeting by 137216 turns. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4200000

theorem next_round (x n : Nat) : rounds x (n+1)=rounds (wind x 67) n := by
  rw [rounds]
  cases wind x 67 <;> rfl

theorem final_round (x n : Nat) : rounds x (n+1)=wind (rounds x n) 67 := by
  induction n generalizing x with
  | zero => rw [next_round,rounds,rounds]
  | succ n ih => rw [next_round,ih,next_round x]

theorem verified : rounds bundle 64=landed := by
  rw [final_round]
  change turn 66 (turn 0 (turn 1 (wind (rounds bundle 63) 64)))=landed
  rw [lastPart,finalThree]

variable {r : Row} {N t n j : Nat}

theorem sectionStep (s : Stock r N) (a : At r t (n+4288) bundle j)
    (b : j<256) (l : 1≤n) (p : n%67=65) (q : t+(n+4288)=N) :
    At r (t+4288) n bundle ((j+8)%256) := by
  have h := laps (n:=n) 64 s a b l p q
  rw [verified] at h
  intro i li
  exact (reindex ⟨i,li⟩ ⟨j,b⟩).symm.trans (h _ li)

theorem bridge (k : Nat) (s : Stock r N) (a : At r t (n+4288*k) bundle j)
    (b : j<256) (l : 1≤n) (p : n%67=65) (q : t+(n+4288*k)=N) :
    At r (t+4288*k) n bundle ((j+8*k)%256) := by
  induction k generalizing t j with
  | zero => simpa [Nat.mod_eq_of_lt b] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at a
    have h := ih (sectionStep s a b (by omega) (by omega) (by omega)) (by omega) (by omega)
    rw [show (j+8*(k+1))%256=((j+8)%256+8*k)%256 by omega,
      show t+4288*(k+1)=t+4288+4288*k by omega]
    exact h

def distance (d : Nat) := 137216*d+137214

theorem arrival (d : Nat) (s : Stock r (distance d)) (a : At r 0 (distance d) bundle j)
    (b : j<8) : At r (distance d-1) 1 stop (j+248) := by
  let k := 31+32*d
  have c : distance d=4286+4288*k := by unfold distance k;omega
  rw [c] at a
  have g := bridge k s a (by omega) (by decide) (by decide) (by omega)
  rw [show (j+8*k)%256=j+248 by unfold k;omega] at g
  have z := laps (n:=65) 63 s g (by omega) (by decide) (by decide) (by omega)
  have e := sweep s z (by omega) (by decide) (by omega) 64 (by decide) (by decide)
  rw [lastPart,show 0+4288*k+67*63+64=distance d-1 by omega] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
