import Rule30.TwoRenewSignPacket
import Rule30.TwoFiveReceiver

/-!
A single stationary detector on the new register's zero test.
The finite patch uses the common period-two exterior. Its position
depends only on the comparator width and the number of radix places.
-/
namespace Rule30.Two.Renewal.Sign.Query
open Feedback Feedback.Five
open Recurrent (translate)
open Routing.Op (LeftEq)

def offset (k : Nat) : Int := 6*k+3

def target (q : Query) (k : Nat) := Receiver.arm (q.elapsed k) adapter
def seed (q : Query) (n k : Nat) : Row := fun i => q.initial n k (q.target k) (i-offset k)
def board (q : Query) (n k : Nat) := Receiver.board (q.elapsed k) adapter (q.seed n k)
def date (q : Query) (k : Nat) := Receiver.date (q.elapsed k) adapter
def size (q : Query) (k : Nat) :=
  Handoff.span (Receiver.rounds (q.elapsed k)) adapter+
  Handoff.delay (Receiver.rounds (q.elapsed k)) adapter
def place (q : Query) (k : Nat) : Int := 6*↑(q.size k)+offset k

theorem coordinate (q : Query) (k : Nat) :
    Receiver.site (q.elapsed k)=offset k-q.distance k := by
  unfold Receiver.site Receiver.slack Receiver.chunks elapsed offset distance
  omega

theorem at_site (q : Query) (n k t : Nat) (j : Int) :
    run (q.board n k) t j=run (q.initial n k (q.target k)) t (j-q.place k) := by
  have e : q.board n k=fun i => q.initial n k (q.target k) (i-q.place k) := by
    funext i
    unfold board Receiver.board Handoff.board Wall.place seed place size
    congr 1;omega
  rw [e,translate]

theorem contact (q : Query) (n k : Nat) (l : n/2<4^k) :
    let z := run (q.seed n k) (q.elapsed k)
    Receiver.Ready z (q.elapsed k) adapter ∧
      z (Receiver.site (q.elapsed k))=decide (q.amount n=0) := by
  have e : Receiver.focus (q.elapsed k) (run (q.seed n k) (q.elapsed k))=
      q.exit (q.initial n k (q.target k)) k := by
    funext i
    unfold seed
    rw [Receiver.focus,translate,exit_site,coordinate]
    congr 1;omega
  obtain ⟨_,_,_,r,_,b⟩ := q.law n k (q.target k) l
  have z := (congrFun e 0).trans r
  rw [Receiver.focus,Int.zero_add] at z
  exact ⟨show LeftEq _ _ by rw [e];exact b,z⟩

theorem accepts (b : Bool) : adapter.action (Receiver.result b)=0 ↔ b=true := by
  cases b <;> decide +kernel

theorem alarm (q : Query) (n k t : Nat) (l : n/2<4^k) :
    detector.fires (run (q.board n k) t) ↔ t=q.date k ∧ q.amount n=0 := by
  rw [board,Receiver.pulse (q.contact n k l).1,accepts,(q.contact n k l).2,decide_eq_true_eq]
  rfl

theorem zero (q : Query) (n k t : Nat) (l : n/2<4^k) :
    detector.fires (run (q.board n k) t) ↔ t=q.date k ∧ ¬q.halts ∧ n≤1 := by
  rw [q.alarm n k t l,←q.accepted,amount]
  cases q.accept <;> simp <;> omega

def install (q : Query) (n k : Nat) : Encoding :=
  Feedback.patch Parity.period (fun _ => -66*(q.size k:Int))
    (fun _ => 72*q.size k+6*k+11) (fun _ => q.board n k)

theorem installed (q : Query) (n k : Nat) (l : n/2<4^k) :
    (q.install n k).row []=q.board n k := by
  apply Feedback.patched
  · intro i h
    change i< -66*(q.size k:Int) at h
    let j := (-66*(q.size k:Int)-i-1).toNat
    have a : Parity.period.read j=decide (j%2=0) := by
      have v : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact v ⟨_,Nat.mod_lt j Parity.period.positive⟩
    have v := Handoff.exterior (Receiver.live (q.contact n k l).1)
    change Pad.Fixed (q.seed n k) (q.size k) at v
    change Parity.period.read j=q.seed n k (i-6*(q.size k:Int))
    rw [a,v _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  intro i h
  change -66*(q.size k:Int)+↑(72*q.size k+6*k+11:Nat)≤i at h
  change q.initial n k (q.target k) (i-6*(q.size k:Int)-offset k)=false
  rw [initial,offset,if_neg (by omega),if_neg (by omega)]

theorem finite_alarm (q : Query) (n k t : Nat) (l : n/2<4^k) :
    detector.fires (run ((q.install n k).row []) t) ↔ t=q.date k ∧ q.amount n=0 := by
  rw [q.installed n k l,q.alarm n k t l]

end Rule30.Two.Renewal.Sign.Query
