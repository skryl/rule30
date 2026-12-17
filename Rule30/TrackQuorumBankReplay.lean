import Rule30.TrackQuorumBankWitness

/-! Replay one proposed header age, derived from the site's
observed diagonal. The finite register stores all sites at and
east of zero at the date of comparison. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def seed (p : CTS.Program) := put true (capsule p)
def repeatFlux (u : Nat) : Nat → Nat
  | 0 => u
  | n+1 => flux (repeatFlux u n)

def replay (p : CTS.Program) (n t : Nat) :=
  repeatFlux (seed p <<< t) (period p*n+1+t)

theorem seedBit (p : CTS.Program) (i : Nat) :
    (seed p).testBit i=(Queue.panel p).e.seed i := by
  cases i with
  | zero =>
    rw [seed,head,Int.natCast_zero]
    exact (Queue.panel p).e.start.1.symm
  | succ i => rw [seed,next,capsuleBit,Int.natCast_add,Int.natCast_one]

theorem loaded (p : CTS.Program) (t i : Nat) :
    (seed p <<< t).testBit i=(Queue.panel p).e.seed (-↑t+i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases l : t≤i
  · rw [decide_eq_true l,Bool.true_and,seedBit,show (↑(i-t:Nat):Int)= -↑t+i by omega]
  rw [decide_eq_false l,Bool.false_and]
  exact ((Queue.panel p).e.start.2 _ (show -(t:Int)+i<0 by omega)).symm

theorem iterateBit {u : Nat} {x : Row} {a : Int}
    (h : ∀i : Nat,u.testBit i=x (a+i)) (k j : Nat) :
    (repeatFlux u k).testBit j=frame x k (a+j) := by
  induction k generalizing j with
  | zero => rw [repeatFlux,h,Ruler.origin]
  | succ k ih =>
    rw [repeatFlux,fluxBit,ih,ih,ih,frame,frame,frame,frame,run,step,
      show a+↑j+↑(k+1:Nat)-1=a+↑j+↑k by omega,
      show a+↑j+↑(k+1:Nat)=a+↑(j+1:Nat)+↑k by omega,
      show a+↑(j+1:Nat)+↑k+1=a+↑(j+2:Nat)+↑k by omega]

theorem replayBit (p : CTS.Program) (n t i : Nat) :
    (replay p n t).testBit i=run ((Queue.panel p).stream n) t i := by
  rw [replay,iterateBit (loaded p t),Ruler.add,(Queue.panel p).fromSeed,
    frame,show -(t:Int)+↑i+↑t=↑i by omega]
  rfl

theorem image (p : CTS.Program) (w : Word) (t : Nat) :
    full p still (trace p w) t=replay p (Queue.launch 0 w) t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [replayBit]
  have u := all p w fixedPath t i
  dsimp only [still] at u
  rw [Int.natCast_zero,Int.zero_add] at u
  exact (u.trans (by rw [Queue.encoded,Queue.install,Queue.Panel.deck]))

end Rule30.TrackQuorum.Bank
