import Rule30.CyclicScanCountOrder
import Rule30.CyclicScanCountColumn

/-! Fixed-column heads and both all-tick alarms on the very same Rule 30 orbit. In particular the head law refers to the original, unpadded source at each individual deletion. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Echo (consumed observe)
open CyclicBank (move beginTape Stops)

def scans (k : Nat) (v : List Bool) :=
  readings (odd v) (motion k (encode v)) k (encode v).length

theorem reads (k : Nat) (v : List Bool) (i : Nat) (l : i≤k) :
    (scans k v i).valid (motion k (encode v)) := by
  refine ⟨?_,ordered _ _ _ _ i⟩
  cases i
  · have a := initial k (encode v) (odd v)
    exact a.2.1.trans a.1.symm
  next i =>
    have a := repeatRead k (encode v) (odd v) (10*((i+1)*(encode v).length))
      (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ l))
    exact a.2.trans a.1.symm

theorem laterTape (k : Nat) (v : List Bool) (i : Nat) (l : i<k) :
    (scans k v (i+1)).tape=(encode v).flatMap (result (odd v)) := by
  exact (repeatRead k (encode v) (odd v) (10*((i+1)*(encode v).length))
    (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ l))).1

theorem retained (k : Nat) (v : List Bool) (i : Nat) (l : i<k) :
    (scans k v (i+1)).tape=generated (odd v) (motion k (encode v)) k (encode v).length :=
  (laterTape k v i l).trans (initial k (encode v) (odd v)).2.2.symm

theorem stateAt (k : Nat) (v : List Bool) (i : Nat) (l : i≤k) :
    move (beginTape v) (consumed v (scans k v) i)=state (odd v) (scans k v i).tape := by
  have a : (scans k v 0).tape=(encode v).flatMap emit := (initial k (encode v) (odd v)).1
  obtain ⟨f,g,p⟩ := rounds v
  induction i with
  | zero => rw [consumed,a];exact f
  | succ i ih =>
    rw [consumed,CyclicBank.move.join,ih (by omega),laterTape _ _ _ l]
    cases i
    · rw [a];exact g
    next i => rw [laterTape _ _ _ (by omega)];exact p

theorem sourceHead (k : Nat) (v : List Bool) (i : Nat) (l : i≤k) (a : Nat)
    (q : a<(scans k v i).due.length) :
    let c := scans k v
    let t := (c i).due[a]
    (move (beginTape v) (consumed v c i+a)).tape.head?=
      some (run ((code k).row v) (shift k (encode v).length+t) (c i).site) := by
  let c := scans k v
  have e := (reads k v i l).1
  have s : a<(scans k v i).tape.length := by rw [←e,List.length_map];exact q
  have t := congrArg (fun w : List Bool => w[a]?) e
  dsimp only at t
  rw [List.getElem?_map,List.getElem?_eq_getElem q,List.getElem?_eq_getElem s] at t
  dsimp only
  rw [CyclicBank.move.join,stateAt k v i l,queueHead _ _ s,←physical]
  exact t.symm

theorem column (k : Nat) (v : List Bool) (t : Nat) :
    Column.firstAt ((code k).row v) t ↔
      Stops (beginTape v) ∧ t=date k (encode v).length (low (encode v))+42 := by
  rw [encoded,stops]
  have a : (tape k v).count true<depth v ↔ high (encode v)=0 := by
    rw [tape,depth,(size _ _).2,threshold]
  have b (p : high (encode v)=0) :
      Column.firstAt ((Balance.code (depth v)).row (tape k v))
        (date k (encode v).length (low (encode v))+42) := by
    rw [vertical,←encoded,first,stops]
    exact ⟨p,rfl⟩
  constructor
  · rintro ⟨x,y⟩
    have z : high (encode v)=0 := by
      rw [Balance.encoded] at x
      exact a.mp (Nat.lt_of_not_le fun e => silent e t x)
    exact ⟨z,Nat.le_antisymm (Nat.le_of_not_gt fun l => y _ l (b z).1)
      (Nat.le_of_not_gt fun l => (b z).2 _ l x)⟩
  rintro ⟨z,rfl⟩
  exact b z

theorem clock (k : Nat) (v : List Bool) (i : Nat) :
    Column.firstAt ((code k).row v) (date k (encode v).length 0+663*i+42) ↔
      haltedAt v (v.length+i) := by
  rw [←elapsed k,encoded,vertical]

theorem quiet (k : Nat) (v : List Bool) (h : ¬Stops (beginTape v)) (t : Nat) :
    ¬Column.seen ((code k).row v) t := by
  rw [encoded,Balance.encoded]
  apply silent
  rw [depth,tape,(size _ _).2]
  exact Nat.le_of_not_gt (fun y => h ((stops _).mpr ((threshold _).mp y)))

end Rule30.CyclicScan.Count
