import Rule30.BobbinEchoRank

/-! A changed raw bit changes later arrivals on distinct rays. The directed influence is checked in Rule 30. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def altered (n : Nat) (k : Fin 6) := trial (delay n) (lag k) (date k)

theorem relation (n t : Nat) (k : Fin 6) :
    site n t 21+↑(index k)=site n t (lag k) := by
  rw [coordinates,coordinates]
  have := (symbols k).1
  unfold index
  omega

theorem startEdit (n : Nat) (k : Fin 6) :
    Top (altered n k (date k)) (site (delay n) (date k) 21) (edited k) := by
  rw [altered,trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega),Nat.sub_self,run]
  intro i
  have g := atDate n k i
  change run (start (delay n)) (date k) _=_ at g
  rw [edited,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=index k
  · subst i
    rw [relation] at g
    rw [relation,CyclicScan.Duet.change.bit,g]
    simp
  have h : site (delay n) (date k) 21+↑i≠site (delay n) (date k) (lag k) := by
    have := relation (delay n) (date k) k
    omega
  rw [CyclicScan.Duet.change.other _ _ _ h,g]
  simp [l,Ne.symm l]

theorem changes (n : Nat) (j k : Fin 6) (f : j.val<4) (l : j.val<k.val) :
    altered n j (date k) (loc n k)=(actual (delay n) (date k) (loc n k) ^^ affected j k) := by
  rw [value]
  have h := (startEdit n j).run (date k-date j) (index k)
  have e := sorted j k l
  rw [frame,relation,
    show site (delay n) (date j) (lag k)+↑(date k-date j)=loc n k by
      unfold loc;rw [coordinates,coordinates];omega,
    displayed j k f l] at h
  rw [altered,trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega),Nat.sub_self,run] at h
  rw [altered,trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega)]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
