import Rule30.BobbinRelayRailTwinQuartetClosureRun
import Rule30.BobbinRelayRailTwinStageRaceLock

/-!
A synchronization strip that leaves the upper count untouched.
Repeated swaps have period sixty in space. Fifteen rays into this
stock, an inverse scan discards four rays and rotates a three-phase
word, irrespective of the entering carry. The advancing cut thus
loses exactly four more rays per earlier tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Neutral
open RingScan Carry Shadow.Control Counter Growth Stage.Race
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 6700

def strip := Stage.periodic 60 Op.swap.bits.testBit
def words : Nat → Nat
  | 0 => 0xc3bf8545c7830a4
  | 1 => 0xc3e527abb3c80f5
  | _ => 0xc409ada588d37f4

def port (i : Nat) := Stage.periodic 60 (words (i%3)).testBit

theorem initial : drop strip 15=port 0 := by
  have e : ∀j : Fin 60,strip (15+j.val)=port 0 j.val := by decide +kernel
  funext j
  have p := e ⟨j%60,by omega⟩
  simp only [drop,strip,port,Stage.periodic] at p ⊢
  rwa [show (15+j%60)%60=(15+j)%60 by omega,Nat.mod_mod] at p

theorem cyclic (i k : Nat) : drop (port i) (60*k)=port i := by
  funext j
  simp only [port,drop,Stage.periodic,Nat.mul_add_mod]

theorem moves : ∀i : Fin 3,∀q : Fin 3,∀j : Fin 60,
    send (Counter.trit q) (port i.val) (4+j.val)=port (i.val+1) j.val := by
  decide +kernel

theorem step (i : Nat) (q : Carry) : drop (send q (port i)) 4=port (i+1) := by
  have known (c : Carry) (j : Nat) (l : j<60) :
      send c (port i) (4+j)=port (i+1) j := by
    have f := moves ⟨i%3,by omega⟩
    have e : port (i%3)=port i := by simp [port]
    have d : port (i%3+1)=port (i+1) := by
      rw [port,port,show (i%3+1)%3=(i+1)%3 by omega]
    change ∀v : Fin 3,∀m : Fin 60,send (Counter.trit v) (port (i%3)) (4+m.val)=
      port (i%3+1) m.val at f
    rw [e,d] at f
    cases c
    · exact f 0 ⟨j,l⟩
    · exact f 1 ⟨j,l⟩
    · exact f 2 ⟨j,l⟩
  funext j
  have e := known (carry q (port i) (60*(j/60))) (j%60) (by omega)
  have p := congrFun (cyclic (i+1) (j/60)) (j%60)
  rw [drop,show 60*(j/60)+j%60=j by omega] at p
  rw [drop,send,show 4+j+1=60*(j/60)+(4+j%60+1) by omega,Guard.Stable.compose,cyclic,p]
  exact e

variable {x : Tape} {n i t : Nat}

theorem next (h : drop x n=port i) : drop (scan x) (n+4)=port (i+1) := by
  rw [Rec.split,handover,h,step]

theorem sweep (h : drop x n=strip) (i : Nat) :
    drop (passes x i) (n+15+4*i)=port i := by
  induction i with
  | zero => rw [passes,Nat.mul_zero,Nat.add_zero,Rec.split,h,initial]
  | succ i ih => rw [passes,Nat.mul_succ,←Nat.add_assoc]; exact next ih

def blocks (t : Nat) := 2*(t/30+2)
def cut (n t : Nat) := n+60*blocks t

theorem resets : ∀i : Fin 15,∀q : Fin 3,
    carry (Counter.trit q) (port i.val) (105-4*i.val)=Lock.key i.val := by
  decide +kernel

theorem stateAt (h : drop x n=strip) (l : i≤t) :
    state (passes x i) (cut n t)=Lock.key i := by
  have f := resets ⟨i%15,by omega⟩
  change ∀q : Fin 3,carry (Counter.trit q) (port (i%15)) (105-4*(i%15))=Lock.key (i%15) at f
  rw [show port (i%15)=port i by rw [port,port,show i%15%3=i%3 by omega],
    show Lock.key (i%15)=Lock.key i by simp [Lock.key]] at f
  have r (q : Carry) : carry q (port i) (105-4*(i%15))=Lock.key i := by
    cases q
    · exact f 0
    · exact f 1
    · exact f 2
  let k := 2*(t/30)+2-i/15
  rw [show cut n t=n+15+4*i+(60*k+(105-4*(i%15))) by unfold cut blocks k;omega,
    along,sweep h,Guard.Stable.compose,cyclic,r]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Neutral
