import Rule30.CanalBallotScreen
import Rule30.CanalBallotGateMatch

/-! One high at site d+54 of the natural field supplies the first
full-length travelling prefix. The eastern tail beyond d+469 is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

def seed : Nat :=
  0x26538f3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620fcba18f9b88bc5968746ec367964b51329c

variable {x : Row} {d : Int}
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

private theorem table : ∀ i : Fin 551,
    seed.testBit i.val=if i.val=133 then false else if i.val=135 then true
    else ground 11 ((614-i.val)%533) := by decide +kernel

theorem load (h : ∀j≤d+469,x j=Gate.board d false true j) :
    Gate.Match x (d-82) 551 13 seed := by
  intro i g
  rw [h _ (by omega),Gate.board]
  by_cases a : i≤d-82
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i=d-82-↑j := ⟨(d-82-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),lower]
    have e := (Poll.seaLower d 11).west.west j
    rw [show d-41-41=d-82 by omega] at e
    exact e
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=d-82+1+↑j := ⟨(i-d+81).toNat,by omega⟩
  have p := table ⟨j,by omega⟩
  dsimp only at p
  rw [upper,p,Poll.sea,show ((d-(d-82+1+↑j))%533).toNat=(614-j)%533 by omega]
  simp only [show d-82+1+↑j=d+52 ↔ j=133 by omega,show d-82+1+↑j=d+54 ↔ j=135 by omega]

private theorem build : Gate.toward 479 13 seed (Gate.advance 479 13 seed)=true ∧
    Gate.advance 479 13 seed%2^72=0x5d966f26a341940adb := by decide +kernel

theorem start (h : ∀j≤d+469,x j=Gate.board d false true j) :
    Screen.Seen (run x 479) (d-82) 11 72 0x5d966f26a341940adb := by
  obtain ⟨a,m⟩ := (load h).play build.1 (by decide)
  refine ⟨a.2.phase (by decide),fun i r => ?_⟩
  rw [←build.2,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and,m.read (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
