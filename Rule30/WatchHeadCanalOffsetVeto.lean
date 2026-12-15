import Rule30.WatchHeadCanalOffsetRaw

/-! The translated generated head, its restored companion, and the
two physical cells of each later comparison. The same site is used
across all flag choices when read at the corresponding date. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
open Cable.Duplex (Response)
open Pivot (domain control)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

def cut := Fork.cut (clock n xs w) (address n+1) (contact n xs)
def stage (k : Nat) := run (physical n xs w) (contact n xs+9*k)
def edited (k : Nat) (j : Bool) := flipCell (stage n xs w k) (Pivot.operand n k j)

private theorem noMarkAt (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (j t a : Nat) (v : Bits) (g : q.E+a=Rotor.Front.Pair.Compass.Queue.launch j (true::v))
    (h : t=q.P*a) :
    ¬q.Mark program.size 3 (Fork.viewed q (j+1) t 0) :=
  Fork.noMark g (Fork.contrast (t:=t) (d:=0) (m:=a) h) _ _

variable (a : xs.length=armSize n)
include a

theorem erased :
    let q := clock n xs (intact n)
    ¬q.Mark program.size 3 (Fork.viewed q (address n+1) (contact n xs) 0) :=
  noMarkAt (clock n xs (intact n)) (address n) (contact n xs) (ageAt n xs)
    ([false,false,false]++stream (Depth.arm ((3*Ratio.half (baseIndex n)+1)/2) false++
      Depth.group ((Ratio.half (baseIndex n)+1)/2)))
    ((atContact n xs _ a (.inl (.inl rfl))).trans (arrival n)) (strobe n xs).symm

theorem cutEq : cut n xs w=Fork.cut (Pivot.clock n w) (address n+1) (time n) := by
  rw [cut,Fork.cut,Fork.cut,actual n xs w,sample n xs w a,location n xs w a,
    Pivot.location n w,Pivot.actual n w]
  rfl

omit a in
private theorem slip {y : Row} {u v d : Nat} (h : 11∣d) (l : d+v=u)
    (s : Silent y u) : Silent y v := by
  refine ⟨s.1,s.2.1,fun k => ?_⟩
  obtain ⟨r,e⟩ := h
  rw [s.2.2 k,pulse,pulse,show (u+k)%11=(v+k)%11 by omega]

theorem shift {y : Row} (j : Nat) (s : Silent y (time n+j)) :
    Silent y (contact n xs+j) :=
  slip (periodic n xs) (by rw [←Nat.add_assoc,date n xs a]) s

theorem intervention : Silent (cut n xs (intact n)) (contact n xs) := by
  rw [cutEq n xs _ a]
  exact slip (periodic n xs) (date n xs a) (Pivot.intervention n)

theorem restore :
    let y := cut n xs (control n)
    Prefix.alarm.eventually y ∧ ∃j,lost y j := by
  rw [cutEq n xs _ a]
  exact Pivot.restore n

theorem onlyRestore (p : domain n w) : (∃j,lost (cut n xs w) j) ↔ w=control n := by
  rw [cutEq n xs w a]
  exact Pivot.onlyRestore n w p

theorem stageEq (k : Nat) : stage n xs w k=Pivot.stage n w k := by
  rw [stage,meet n xs w a,Pivot.stage,run_add]
  rfl

theorem editedEq (k : Nat) (j : Bool) : edited n xs w k j=Pivot.edited n w k j := by
  rw [edited,stageEq n xs w a]
  rfl

variable {k : Nat}

theorem essential (l : k<count n) (j : Bool) :
    Silent (edited n xs (intact n) k j) (contact n xs+9*k) := by
  rw [editedEq n xs _ a]
  exact shift n xs a _ (Pivot.essential n l j)

variable (i : Nat) (z : Bool) (h : i<n)
include h

theorem veto :
    let m := Pivot.cell n (i+1)
    let y := stage n xs (defect n i z) (i+1)
    Cable.Duplex.read y m=(false,true) ∧ y m=Pivot.signal n (defect n i z) ∧ run y 9 (m-7)=false := by
  rw [stageEq n xs _ a]
  exact Pivot.veto n i z h

theorem rescue (j : Bool) :
    Response (edited n xs (defect n i z) (i+1) j) (contact n xs+9*(i+1))
      (Pivot.signal n (defect n i z)) := by
  rw [editedEq n xs _ a]
  have f := Pivot.rescue n i z h j
  exact ⟨f.1,f.2.1,fun e => shift n xs a _ (f.2.2 e)⟩

theorem elsewhere (l : k<count n) (b : k≠i+1) (j : Bool) :
    Silent (edited n xs (defect n i z) k j) (contact n xs+9*k) := by
  rw [editedEq n xs _ a]
  exact shift n xs a _ (Pivot.elsewhere n i z h l b j)

end Rule30.SparseTag.Square.Offset
