import Rule30.TagRelayHead

/-! A literal old digit at the very same contact as a live admission.
All eight incoming labels survive the read. The old digit is supplied
only by this turn's program, and never consulted on a later turn. -/
namespace Rule30.TagRelay.Head.Old
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (Steps)
open Plan.Packed (join)
open Stride (elapsed checkSteps parse)

def lead := List.replicate 504 (0 : Key) ++ Hub.keys "0022220001002000100200010000010020000001001"
def back (b : Bool) := if b then
    List.replicate 99 (0 : Key) ++ Hub.keys "000002000100000100200010000010020000001002220001000000"
  else List.replicate 90 (0 : Key) ++ Hub.keys "0020001002000100100200000010020000001001001001001000000"
def src (i : Value) : Phase := [8,0,1,2,4,5,6,7][i.val]!
def dst (b : Bool) (i : Value) : Phase :=
  [8,2,4,5,7,6,3,1,4,2,3,5,7,6,1,8][8*b.toNat+i.val]!
def op (b : Bool) : Nat := if b then 2502 else 357870
def unwind (b : Bool) := (if b then 20840 else 328479) :: List.replicate 6 327684
def gate (b : Bool) (y : Row) := batch Toggle.first (batch (op b::unwind b) y)
def span (i : Value) : Nat := [23,13,13,16,20,22,23,21][i.val]!
def raw (i : Value) : Nat := [2567811,112,1560,33283,106968,3913123,91840,769176][i.val]!
def cells (b : Bool) (i : Value) : Nat :=
  [27,16,18,21,25,27,23,25,27,16,18,21,25,27,23,25][8*b.toNat+i.val]!
def shell (b : Bool) (i : Value) : Nat :=
  [65769655,34999,221287,1303543,31306343,9649143,2847735,18229351,65912695,51083,231391,1526903,31061247,9858167,3094443,17965023][8*b.toNat+i.val]!
private def cut (b : Bool) (i : Value) : String :=
  ["11333","11333","13133","11333","11333","11333","11333","11333","11333","11333","13133","11333","11333","11333","11333","11333"][8*b.toNat+i.val]!
private def spinIn (i : Value) : Steps := [
  [(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333"),(23,"13333")],
  [(10,"33313"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133")],
  [(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333")],
  [(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(11,"31333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333")],
  [(11,"31333"),(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333")],
  [(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")],
  [(11,"31333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333")]][i.val]!
private def spinOut (b : Bool) (i : Value) : Steps := [
  [(24,"33331"),(23,"13333"),(25,"13333"),(27,"13333"),(27,"13333"),(25,"13333"),(26,"33313"),(28,"33133")],
  [(14,"13333"),(16,"13333"),(13,"13333"),(11,"33313"),(11,"31333"),(12,"31333"),(13,"33133"),(13,"13333")],
  [(16,"13333"),(17,"13333"),(18,"13333"),(19,"33133"),(21,"31333"),(21,"33133"),(21,"13333"),(23,"13333")],
  [(18,"33331"),(15,"13333"),(13,"1133311"),(11,"33331"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333")],
  [(22,"13333"),(22,"13333"),(23,"31333"),(24,"33331"),(24,"31333"),(26,"13333"),(27,"33331"),(25,"13333")],
  [(23,"13333"),(20,"13333"),(22,"13333"),(20,"13333"),(17,"13333"),(16,"33331"),(17,"31333"),(19,"33331")],
  [(21,"13333"),(23,"33331"),(23,"13333"),(25,"13333"),(26,"31333"),(26,"13333"),(28,"31333"),(28,"13333")],
  [(23,"13333"),(24,"13333"),(24,"33313"),(25,"31333"),(27,"13333"),(26,"13333"),(28,"31333"),(28,"13333")],
  [(24,"33331"),(25,"33133"),(25,"13333"),(27,"31333"),(28,"13333"),(25,"13333"),(23,"1331131"),(20,"33313")],
  [(13,"13333"),(11,"13333"),(13,"13333"),(14,"33331"),(14,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(15,"13333"),(15,"31333"),(14,"33331"),(14,"13333"),(12,"13333"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(18,"33331"),(19,"31333"),(16,"1133311"),(15,"13333"),(15,"31333"),(15,"31333"),(16,"31333"),(17,"13333")],
  [(22,"13333"),(22,"13333"),(19,"13333"),(18,"13333"),(19,"31333"),(20,"13333"),(22,"13333"),(23,"13333")],
  [(23,"13333"),(25,"13333"),(25,"13333"),(27,"33133"),(29,"31333"),(31,"13333"),(33,"13333"),(35,"13333")],
  [(21,"13333"),(20,"13333"),(20,"13333"),(22,"31333"),(23,"31333"),(21,"13333"),(23,"13333"),(24,"33331")],
  [(23,"13333"),(25,"33331"),(27,"13333"),(29,"13333"),(28,"13333"),(28,"13333"),(27,"33331"),(28,"13333")]][8*b.toNat+i.val]!

set_option maxRecDepth 7000
set_option maxHeartbeats 100000000

theorem leadCost : cost lead=585 := by decide +kernel
theorem backCost (b : Bool) : cost (back b)=189 := by decide +revert +kernel

private theorem still (n : Nat) (u : Phase) :
    Holly.apply (List.replicate (9*n) 0) u=u := by
  have h : ∀v : Phase,Holly.apply (List.replicate 9 0) v=v := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←List.replicate_append_replicate,Holly.apply.add,ih,h]

theorem route (i : Value) : Holly.apply lead (entry (arrive (label i)))=src i := by
  rw [lead,Holly.apply.add,show 504=9*56 by decide,still]
  decide +revert +kernel

theorem leave (b : Bool) (i : Value) : Holly.apply (back b) (dst b i)=entry i := by
  cases b
  · rw [back,if_neg (by decide),Holly.apply.add,show 90=9*10 by decide,still]
    decide +revert +kernel
  rw [back,if_pos rfl,Holly.apply.add,show 99=9*11 by decide,still]
  decide +revert +kernel

theorem safe (b : Bool) : (op b :: unwind b).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +revert +kernel

theorem enter (i : Value) :
    check (span i) (raw i) Toggle.first (spinIn i) (width (src i)) (data (src i))=true := by
  decide +revert +kernel

theorem contact (b : Bool) (i : Value) :
    elapsed (parse (cut b i))=11 ∧
    checkSteps (shell b i) (cells b i) (19+span i) (join 1 19 (op b) (raw i))
      (parse (cut b i))=true ∧ 10<cells b i ∧ (shell b i).testBit 10=b := by
  decide +revert +kernel

theorem exit (b : Bool) (i : Value) :
    check (width (dst b i)) (data (dst b i)) (op b :: unwind b)
      (spinOut b i) (span i) (raw i)=true := by decide +revert +kernel

variable {b : Bool} {i : Value} {x y : Row}

theorem middle (h : Held x (gate b y) (src i)) :
    Stored (frame x 10) (batch (op b::unwind b) y) (span i) (raw i) :=
  Holly.route Toggle.guards.1 h (enter i)

theorem pin (h : Held x (gate b y) (src i)) : run x 141 (-58)=b := by
  have v := middle h
  have g : guard (op b)=true := by
    have a := safe b
    rw [List.all_cons,Bool.and_eq_true] at a
    exact a.1
  have z : Rule30.Packet.Has (frame x 10) (-19) 19 (op b) :=
    (Routing.Op.readied (shielded g) (y:=batch (unwind b) y) v.base).1
  obtain ⟨u,w,n,r⟩ := contact b i
  have c := Stride.sound (z.append v.word) w
  rw [u] at c
  rw [show 141=13*10+11 by decide,resume]
  exact (c _ n).symm.trans r

theorem cross (h : Held x (gate b y) (src i)) : Held (frame x 18) y (dst b i) := by
  have g := Holly.route (safe b) (middle h) (exit b i)
  rwa [←frame_add,show (op b :: unwind b).length=8 by rfl] at g

def path (b : Bool) : Path :=
  ⟨lead,gate b,back b,src,dst b,fun _ => b,id,leadCost,backCost b,route,
    fun h => pin h,fun h => cross h,leave b⟩
def card (b : Bool) := (path b).card

theorem keeps (b : Bool) (i : Value) : (card b).step i=i := rfl

end Rule30.TagRelay.Head.Old
