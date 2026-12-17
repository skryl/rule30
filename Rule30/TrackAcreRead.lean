import Rule30.TrackAcreStore

/-! The later pass uses each delayed command exactly once. At all
lengths its incoming state counts the parity of the earlier Y records. -/
namespace Rule30.TrackAcre
open Watched.Control.Seven.Edge.Sound
open RelayGate
open TrackRibbon (Group useful Posted burst odd focus)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

theorem quiet (k : Nat) : Fold.parity (zero k)=false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show zero (k+1)=false::zero k from rfl,Fold.parity,ih];rfl

theorem quiet_tail (gs : List Group) (b : Bool) : Fold.parity (tail gs b)=false := by
  induction gs with
  | nil => cases b <;> rfl
  | cons g gs ih =>
    change Fold.parity (rest g++tail gs b)=_
    rw [Fold.join,ih,Bool.xor_false]
    rcases g with ⟨u,v,d,c⟩
    cases u <;> cases v <;> cases c <;> rfl

theorem count_early (gs : List Group) (i : Nat) :
    Fold.parity (early i (gs.map useful))=Fold.parity (gs.flatMap TrackRibbon.block) := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,early,Fold.join,quiet,Bool.false_xor,Fold.parity,Fold.parity,ih,
      List.flatMap_cons,Fold.join,TrackRibbon.block_phase]
    cases useful g <;> cases Fold.parity (gs.flatMap TrackRibbon.block) <;> rfl

theorem parity (gs : List Group) (b : Bool) : Fold.parity (word gs b)=odd (burst gs) := by
  rw [word,Fold.join,quiet_tail,count_early,Bool.xor_false,TrackRibbon.phase]

theorem launch (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    Posted (install gs b) (count gs.length) (index u.length)
      (useful g::true::(early (u.length+1) (v.map useful) ++ tail gs b)) (odd (burst u)) := by
  let gs := u++g::v
  let left := early 0 (u.map useful) ++ zero (wait u.length)
  let right := useful g::true::(early (u.length+1) (v.map useful) ++ tail gs b)
  have e : word gs b=left++right := split u v g b
  have p : left.length=index u.length := by
    have h := width (u.map useful) 0
    rw [start,Nat.zero_add,List.length_map,Nat.zero_add] at h
    rw [show left=_ from rfl,List.length_append,h,zero,List.length_replicate,(pause _).2]
  have f : Fold.parity left=odd (burst u) := by
    unfold left
    rw [Fold.join,quiet,count_early,Bool.xor_false,TrackRibbon.phase]
  have h := TrackRibbon.pressed left right
  rw [←e,size,p,f] at h
  exact h

def outlet (x : Row) (n i : Nat) :=
  TrackBrake.trim (TrackRibbon.last.map (TrackRibbon.probe (focus x n (index i))))
def group (x : Row) (n i : Nat) : TrackRibbon.Triple :=
  ((issued x n i).1,(issued x n i).2,outlet x n i)
def gather (x : Row) (n : Nat) : Nat → Nat → TrackRibbon.Triple
  | _,0 => ([],[],[])
  | i,m+1 => TrackRibbon.add (group x n i) (gather x n (i+1) m)

theorem window (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    group (install gs b) (count gs.length) u.length=
      TrackRibbon.expected (useful g) (odd (burst u)) := by
  have e := (launch u v g b).pins
  dsimp only
  rw [group,records]
  exact congrArg (fun y => (Weave.input (Track.emit TrackRibbon.program (useful g)),
    TrackKiln.ledger (Track.emit TrackRibbon.program (useful g)),y.2.2)) e

theorem gathered (gs u v : List Group) (b : Bool) (a : gs=u++v) :
    gather (install gs b) (count gs.length) u.length v.length=
      TrackRibbon.report (burst v) (odd (burst u)) := by
  induction v generalizing u with
  | nil => cases odd (burst u) <;> rfl
  | cons g v ih =>
    have h := ih (u++[g]) (by simp [a])
    have p : odd (burst (u++[g]))=(odd (burst u) ^^ !useful g) := by
      rw [←TrackRibbon.phase,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Fold.join,TrackRibbon.phase,TrackRibbon.block_phase]
    rw [List.length_append,List.length_singleton,p] at h
    subst gs
    rw [List.length_cons,gather,window,h,TrackRibbon.join]

theorem all (gs : List Group) (b : Bool) :
    gather (install gs b) (count gs.length) 0 gs.length=
      TrackRibbon.sourceTapes (TrackRibbon.input gs b) := by
  rw [TrackRibbon.actual]
  exact gathered gs [] gs b rfl

theorem release (gs : List Group) (b : Bool) :
    Shell.At (install gs b) (Fold.endAt (count gs.length)) 0 (!odd (burst gs)) := by
  have h := Penta.Parity.result (word gs b)
  rw [size,←Penta.Parity.bit,parity] at h
  exact h

theorem detects (gs : List Group) (b : Bool) (e : TrackRibbon.permitted (gs.map useful)) :
    alarmBit.eventually (install gs b) ↔ Halts CTS.next CTS.halted
      (TrackRibbon.source (TrackRibbon.input gs b)) := by
  rw [(Shell.verdict (release gs b)).1,Bool.not_eq_true',TrackRibbon.criterion gs b (TrackRibbon.admits e)]

end Rule30.TrackAcre
