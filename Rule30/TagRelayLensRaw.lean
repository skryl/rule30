import Rule30.TagRelayHead

/-! A single 18-command contact can display a predicate of *any*
weight on eight incoming packets, preserving their full distinction.
The two exceptional commands are at slots 10 and 11, numbered from 0. -/
namespace Rule30.TagRelay.Lens
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (Steps)
open Plan.Packed (join)
open Stride (elapsed checkSteps parse)

abbrev Weight := Fin 9
def src (a : Weight) (i : Value) : Phase :=
  [0,1,2,4,5,6,7,8,1,2,4,5,6,7,8,3,2,3,5,6,7,8,0,4,0,1,3,7,8,4,5,6,2,4,5,6,0,3,7,8,0,4,7,1,2,5,6,8,3,6,0,1,4,5,7,8,3,0,1,4,5,6,7,8,0,1,2,4,5,6,7,8][8*a.val+i.val]!
def dst (a : Weight) (i : Value) : Phase :=
  [2,4,5,7,6,3,1,8,8,3,4,6,5,2,0,1,8,3,2,6,1,5,0,4,3,0,2,6,4,7,1,8,7,2,1,3,8,6,5,4,7,5,6,3,4,1,8,2,1,7,4,2,5,0,8,3,8,3,7,5,1,6,4,2,2,3,5,7,6,1,8,4][8*a.val+i.val]!
def bit (a : Weight) (i : Value) := decide (8≤i.val+a.val)
def op (a : Weight) : Nat := [357870,3079,318486,1032,170,334452,107742,2187,2502][a.val]!
def unwind (a : Weight) := [328479,304802,141708,5369,450871,392253,3899,446369,20840][a.val]! :: List.replicate 6 327684
def stage (a : Weight) (y : Row) := batch Toggle.first (batch (op a::unwind a) y)
private def span (p : Phase) : Nat := [13,13,16,18,20,22,23,21,23][p.val]!
private def raw (p : Phase) : Nat := [112,1560,33283,119136,106968,3913123,91840,769176,2567811][p.val]!
private def cells (a : Weight) (i : Value) : Nat :=
  [16,18,21,25,27,23,25,27,18,21,25,27,23,25,27,22,21,22,27,23,25,27,15,25,16,18,22,25,27,25,27,23,21,25,27,23,16,22,25,27,16,25,25,18,21,27,23,27,22,23,16,18,25,27,25,27,22,16,18,25,27,23,25,27,16,18,21,25,27,23,25,27][8*a.val+i.val]!
private def shell (a : Weight) (i : Value) : Nat :=
  [34999,221287,1303543,31306343,9649143,2847735,18229351,65769655,229748,1526692,31060692,9857956,3092868,17963380,65910948,1316420,1210843,1241115,9626075,2796059,18293583,65676123,30235,31214671,51659,232191,1317675,17961727,65909623,31063615,9856631,3095771,1524333,31062717,9855597,3094613,52941,1318037,17962645,65910637,57582,31309870,18248622,210350,1283214,9662094,2824174,65791438,1398985,3039433,16073,173641,30936713,9957289,18085449,65832489,1315646,50910,230942,31061470,9858542,3094270,17964574,65912558,51083,231391,1526903,31061247,9858167,3094443,17965023,65912695][8*a.val+i.val]!
private def cut (a : Weight) (i : Value) : String :=
  ["11333","13133","11333","11333","11333","11333","11333","11333","13133","11333","11333","11333","11333","11333","11333","31133","11333","31133","11333","11333","11333","11333","11333","11333","11333","13133","31133","11333","11333","11333","11333","11333","11333","11333","11333","11333","11333","31133","11333","11333","11333","11333","11333","13133","11333","11333","11333","11333","31133","11333","11333","13133","11333","11333","11333","11333","31133","11333","13133","11333","11333","11333","11333","11333","11333","13133","11333","11333","11333","11333","11333","11333"][8*a.val+i.val]!
private def spinIn (p : Phase) : Steps := [
  [(10,"33313"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133")],
  [(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333")],
  [(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331")],
  [(11,"31333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333")],
  [(11,"31333"),(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333")],
  [(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")],
  [(11,"31333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333")],
  [(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333"),(21,"13333"),(23,"13333")]][p.val]!
private def spinOut (a : Weight) (i : Value) : Steps := [
  [(14,"13333"),(16,"13333"),(13,"13333"),(11,"33313"),(11,"31333"),(12,"31333"),(13,"33133"),(13,"13333")],
  [(16,"13333"),(17,"13333"),(18,"13333"),(19,"33133"),(21,"31333"),(21,"33133"),(21,"13333"),(23,"13333")],
  [(18,"33331"),(15,"13333"),(13,"1133311"),(11,"33331"),(10,"13333"),(12,"13333"),(11,"13333"),(11,"13333")],
  [(22,"13333"),(22,"13333"),(23,"31333"),(24,"33331"),(24,"31333"),(26,"13333"),(27,"33331"),(25,"13333")],
  [(23,"13333"),(20,"13333"),(22,"13333"),(20,"13333"),(17,"13333"),(16,"33331"),(17,"31333"),(19,"33331")],
  [(21,"13333"),(23,"33331"),(23,"13333"),(25,"13333"),(26,"31333"),(26,"13333"),(28,"31333"),(28,"13333")],
  [(23,"13333"),(24,"13333"),(24,"33313"),(25,"31333"),(27,"13333"),(26,"13333"),(28,"31333"),(28,"13333")],
  [(24,"33331"),(23,"13333"),(25,"13333"),(27,"13333"),(27,"13333"),(25,"13333"),(26,"33313"),(28,"33133")],
  [(15,"13333"),(18,"31333"),(17,"13333"),(19,"33331"),(17,"13333"),(17,"13333"),(20,"33133"),(23,"13333")],
  [(18,"33331"),(20,"31333"),(22,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131")],
  [(22,"13333"),(23,"13333"),(25,"13333"),(23,"13333"),(24,"13333"),(21,"13333"),(21,"13333"),(23,"13333")],
  [(23,"13333"),(24,"13333"),(24,"13333"),(23,"13333"),(23,"13333"),(22,"13333"),(22,"13333"),(19,"33331")],
  [(21,"13333"),(19,"33313"),(17,"33133"),(19,"13333"),(17,"13333"),(19,"13333"),(20,"13333"),(20,"13333")],
  [(23,"13333"),(24,"33133"),(27,"33313"),(26,"13333"),(24,"13333"),(23,"13333"),(23,"33331"),(25,"13333")],
  [(24,"33331"),(24,"33133"),(25,"13333"),(24,"13333"),(24,"13333"),(24,"33331"),(25,"13333"),(25,"13333")],
  [(20,"31333"),(21,"13333"),(21,"31333"),(23,"31333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")],
  [(18,"33331"),(17,"13333"),(18,"33331"),(19,"13333"),(21,"13333"),(19,"33331"),(20,"31333"),(21,"13333")],
  [(20,"31333"),(17,"33331"),(18,"33331"),(21,"31333"),(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131")],
  [(23,"13333"),(22,"13333"),(23,"13333"),(24,"13333"),(25,"13333"),(24,"13333"),(22,"13333"),(23,"13333")],
  [(21,"13333"),(25,"13333"),(26,"13333"),(25,"13333"),(26,"33133"),(29,"13333"),(30,"31333"),(28,"13333")],
  [(23,"13333"),(21,"13333"),(23,"13333"),(25,"13333"),(24,"31333"),(25,"13333"),(25,"13333"),(24,"33331")],
  [(24,"33331"),(25,"13333"),(23,"13333"),(21,"13333"),(21,"33133"),(21,"13333"),(23,"13333"),(21,"33331")],
  [(12,"13333"),(13,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(12,"31333")],
  [(22,"13333"),(21,"13333"),(21,"13333"),(21,"31333"),(22,"13333"),(23,"13333"),(24,"13333"),(25,"13333")],
  [(13,"13333"),(11,"13333"),(10,"33313"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(15,"13333"),(14,"31333"),(16,"33133"),(17,"13333"),(17,"13333"),(20,"33133"),(23,"13333"),(23,"13333")],
  [(20,"31333"),(20,"13333"),(21,"33313"),(20,"31333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333")],
  [(23,"13333"),(25,"33133"),(21,"13333"),(23,"33133"),(24,"13333"),(25,"13333"),(25,"33133"),(25,"13333")],
  [(24,"33331"),(25,"33133"),(24,"13333"),(24,"13333"),(22,"13333"),(20,"33133"),(21,"13333"),(20,"13333")],
  [(22,"13333"),(23,"13333"),(24,"33313"),(27,"13333"),(31,"31333"),(30,"31333"),(32,"13333"),(33,"33331")],
  [(23,"13333"),(23,"33331"),(23,"13333"),(25,"13333"),(28,"33313"),(28,"33133"),(31,"13333"),(32,"13333")],
  [(21,"13333"),(21,"13333"),(22,"33133"),(23,"33133"),(22,"13333"),(19,"33331"),(20,"31333"),(21,"13333")],
  [(18,"33331"),(22,"31333"),(24,"33331"),(24,"31333"),(24,"31333"),(26,"33331"),(27,"13333"),(24,"13333")],
  [(22,"13333"),(22,"13333"),(23,"33331"),(26,"33133"),(25,"13333"),(25,"31333"),(24,"33331"),(25,"13333")],
  [(23,"13333"),(23,"33313"),(23,"13333"),(22,"33133"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")],
  [(21,"13333"),(18,"13333"),(18,"33313"),(18,"13333"),(19,"13333"),(19,"13333"),(17,"13333"),(19,"13333")],
  [(13,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333")],
  [(20,"31333"),(20,"13333"),(19,"1131313"),(23,"33313"),(24,"13333"),(26,"31333"),(28,"31333"),(26,"13333")],
  [(23,"13333"),(26,"33133"),(28,"13333"),(27,"13333"),(25,"13333"),(26,"13333"),(26,"31333"),(29,"13333")],
  [(24,"33331"),(23,"33133"),(26,"31333"),(23,"31333"),(25,"13333"),(27,"33133"),(28,"13333"),(30,"31333")],
  [(13,"13333"),(12,"31333"),(13,"31333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")],
  [(22,"13333"),(22,"13333"),(25,"13333"),(26,"13333"),(26,"1311331"),(24,"13333"),(24,"13333"),(26,"33331")],
  [(23,"13333"),(24,"33331"),(26,"33331"),(25,"31333"),(27,"33313"),(29,"13333"),(32,"13333"),(31,"31333")],
  [(16,"13333"),(15,"13333"),(17,"13333"),(17,"13333"),(19,"13333"),(19,"13333"),(17,"13333"),(19,"13333")],
  [(18,"33331"),(17,"13333"),(16,"13333"),(17,"31333"),(19,"13333"),(17,"13333"),(19,"13333"),(20,"13333")],
  [(23,"13333"),(22,"13333"),(24,"31333"),(26,"13333"),(27,"31333"),(30,"13333"),(32,"33133"),(32,"13333")],
  [(21,"13333"),(22,"13333"),(20,"33331"),(24,"13333"),(24,"13333"),(24,"31333"),(26,"33331"),(26,"13333")],
  [(24,"33331"),(26,"13333"),(27,"31333"),(26,"13333"),(28,"13333"),(29,"13333"),(28,"13333"),(27,"13333")],
  [(20,"31333"),(22,"13333"),(23,"13333"),(25,"33313"),(22,"13333"),(23,"13333"),(23,"13333"),(24,"33331")],
  [(21,"13333"),(20,"13333"),(21,"13333"),(22,"33331"),(25,"13333"),(25,"33133"),(25,"13333"),(26,"33313")],
  [(14,"13333"),(14,"13333"),(17,"13333"),(19,"13333"),(19,"13333"),(17,"13333"),(19,"13333"),(20,"13333")],
  [(16,"13333"),(18,"33313"),(18,"13333"),(17,"13333"),(14,"13333"),(13,"33331"),(13,"33133"),(13,"13333")],
  [(22,"13333"),(21,"13333"),(22,"33313"),(24,"13333"),(25,"33313"),(27,"13333"),(26,"13333"),(26,"33331")],
  [(23,"13333"),(24,"33313"),(23,"31333"),(24,"31333"),(25,"33313"),(27,"13333"),(30,"13333"),(32,"33133")],
  [(23,"13333"),(24,"33331"),(23,"13333"),(24,"13333"),(24,"13333"),(24,"31333"),(26,"33331"),(26,"13333")],
  [(24,"33331"),(27,"33331"),(28,"13333"),(29,"13333"),(32,"31333"),(33,"13333"),(36,"13333"),(38,"33331")],
  [(20,"31333"),(22,"13333"),(21,"13333"),(19,"13333"),(21,"13333"),(19,"33331"),(20,"31333"),(21,"13333")],
  [(13,"13333"),(15,"13333"),(17,"13333"),(17,"13333"),(19,"13333"),(19,"13333"),(17,"13333"),(19,"13333")],
  [(15,"13333"),(14,"33313"),(12,"13333"),(16,"33331"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")],
  [(22,"13333"),(23,"13333"),(27,"31333"),(29,"33331"),(29,"13333"),(28,"33313"),(25,"33331"),(26,"13333")],
  [(23,"13333"),(23,"13333"),(21,"33313"),(21,"31333"),(23,"31333"),(21,"13333"),(23,"13333"),(24,"33331")],
  [(21,"13333"),(19,"33331"),(19,"33133"),(20,"33331"),(18,"13333"),(19,"13333"),(21,"13333"),(19,"33331")],
  [(23,"13333"),(26,"33133"),(28,"33331"),(27,"13333"),(28,"31333"),(30,"13333"),(32,"13333"),(33,"31333")],
  [(24,"33331"),(25,"33133"),(22,"13333"),(26,"33133"),(25,"33331"),(24,"13333"),(26,"13333"),(27,"13333")],
  [(13,"13333"),(11,"13333"),(13,"13333"),(14,"33331"),(14,"13333"),(12,"13333"),(13,"33133"),(13,"13333")],
  [(15,"13333"),(15,"31333"),(14,"33331"),(14,"13333"),(12,"13333"),(13,"33133"),(13,"13333"),(16,"13333")],
  [(18,"33331"),(19,"31333"),(16,"1133311"),(15,"13333"),(15,"31333"),(15,"31333"),(16,"31333"),(17,"13333")],
  [(22,"13333"),(22,"13333"),(19,"13333"),(18,"13333"),(19,"31333"),(20,"13333"),(22,"13333"),(23,"13333")],
  [(23,"13333"),(25,"13333"),(25,"13333"),(27,"33133"),(29,"31333"),(31,"13333"),(33,"13333"),(35,"13333")],
  [(21,"13333"),(20,"13333"),(20,"13333"),(22,"31333"),(23,"31333"),(21,"13333"),(23,"13333"),(24,"33331")],
  [(23,"13333"),(25,"33331"),(27,"13333"),(29,"13333"),(28,"13333"),(28,"13333"),(27,"33331"),(28,"13333")],
  [(24,"33331"),(25,"33133"),(25,"13333"),(27,"31333"),(28,"13333"),(25,"13333"),(23,"1331131"),(20,"33313")]][8*a.val+i.val]!

set_option maxRecDepth 10000
set_option maxHeartbeats 250000000

private theorem allWeights (a : Weight) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide +revert +kernel

private theorem safe0 : (op 0 :: unwind 0).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe1 : (op 1 :: unwind 1).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe2 : (op 2 :: unwind 2).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe3 : (op 3 :: unwind 3).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe4 : (op 4 :: unwind 4).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe5 : (op 5 :: unwind 5).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe6 : (op 6 :: unwind 6).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe7 : (op 7 :: unwind 7).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

private theorem safe8 : (op 8 :: unwind 8).all guard=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  have u : guard 327684=true := by simpa using h
  simp [unwind,u]
  decide +kernel

theorem safe (a : Weight) : (op a :: unwind a).all guard=true := by
  rcases allWeights a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8

theorem distinct (a : Weight) (i j : Value) : dst a i=dst a j ↔ i=j := by
  decide +revert +kernel

private theorem enter (p : Phase) :
    check (span p) (raw p) Toggle.first (spinIn p) (width p) (data p)=true := by
  decide +revert +kernel

private theorem contact0 (i : Value) :
    elapsed (parse (cut 0 i))=11 ∧
    checkSteps (shell 0 i) (cells 0 i) (19+span (src 0 i))
      (join 1 19 (op 0) (raw (src 0 i))) (parse (cut 0 i))=true ∧
    10<cells 0 i ∧ (shell 0 i).testBit 10=bit 0 i := by decide +revert +kernel

private theorem contact1 (i : Value) :
    elapsed (parse (cut 1 i))=11 ∧
    checkSteps (shell 1 i) (cells 1 i) (19+span (src 1 i))
      (join 1 19 (op 1) (raw (src 1 i))) (parse (cut 1 i))=true ∧
    10<cells 1 i ∧ (shell 1 i).testBit 10=bit 1 i := by decide +revert +kernel

private theorem contact2 (i : Value) :
    elapsed (parse (cut 2 i))=11 ∧
    checkSteps (shell 2 i) (cells 2 i) (19+span (src 2 i))
      (join 1 19 (op 2) (raw (src 2 i))) (parse (cut 2 i))=true ∧
    10<cells 2 i ∧ (shell 2 i).testBit 10=bit 2 i := by decide +revert +kernel

private theorem contact3 (i : Value) :
    elapsed (parse (cut 3 i))=11 ∧
    checkSteps (shell 3 i) (cells 3 i) (19+span (src 3 i))
      (join 1 19 (op 3) (raw (src 3 i))) (parse (cut 3 i))=true ∧
    10<cells 3 i ∧ (shell 3 i).testBit 10=bit 3 i := by decide +revert +kernel

private theorem contact4 (i : Value) :
    elapsed (parse (cut 4 i))=11 ∧
    checkSteps (shell 4 i) (cells 4 i) (19+span (src 4 i))
      (join 1 19 (op 4) (raw (src 4 i))) (parse (cut 4 i))=true ∧
    10<cells 4 i ∧ (shell 4 i).testBit 10=bit 4 i := by decide +revert +kernel

private theorem contact5 (i : Value) :
    elapsed (parse (cut 5 i))=11 ∧
    checkSteps (shell 5 i) (cells 5 i) (19+span (src 5 i))
      (join 1 19 (op 5) (raw (src 5 i))) (parse (cut 5 i))=true ∧
    10<cells 5 i ∧ (shell 5 i).testBit 10=bit 5 i := by decide +revert +kernel

private theorem contact6 (i : Value) :
    elapsed (parse (cut 6 i))=11 ∧
    checkSteps (shell 6 i) (cells 6 i) (19+span (src 6 i))
      (join 1 19 (op 6) (raw (src 6 i))) (parse (cut 6 i))=true ∧
    10<cells 6 i ∧ (shell 6 i).testBit 10=bit 6 i := by decide +revert +kernel

private theorem contact7 (i : Value) :
    elapsed (parse (cut 7 i))=11 ∧
    checkSteps (shell 7 i) (cells 7 i) (19+span (src 7 i))
      (join 1 19 (op 7) (raw (src 7 i))) (parse (cut 7 i))=true ∧
    10<cells 7 i ∧ (shell 7 i).testBit 10=bit 7 i := by decide +revert +kernel

private theorem contact8 (i : Value) :
    elapsed (parse (cut 8 i))=11 ∧
    checkSteps (shell 8 i) (cells 8 i) (19+span (src 8 i))
      (join 1 19 (op 8) (raw (src 8 i))) (parse (cut 8 i))=true ∧
    10<cells 8 i ∧ (shell 8 i).testBit 10=bit 8 i := by decide +revert +kernel

private theorem contact (a : Weight) (i : Value) :
    elapsed (parse (cut a i))=11 ∧
    checkSteps (shell a i) (cells a i) (19+span (src a i))
      (join 1 19 (op a) (raw (src a i))) (parse (cut a i))=true ∧
    10<cells a i ∧ (shell a i).testBit 10=bit a i := by
  rcases allWeights a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact contact0 i
  · exact contact1 i
  · exact contact2 i
  · exact contact3 i
  · exact contact4 i
  · exact contact5 i
  · exact contact6 i
  · exact contact7 i
  · exact contact8 i

private theorem exit0 (i : Value) :
    check (width (dst 0 i)) (data (dst 0 i)) (op 0 :: unwind 0)
      (spinOut 0 i) (span (src 0 i)) (raw (src 0 i))=true := by decide +revert +kernel

private theorem exit1 (i : Value) :
    check (width (dst 1 i)) (data (dst 1 i)) (op 1 :: unwind 1)
      (spinOut 1 i) (span (src 1 i)) (raw (src 1 i))=true := by decide +revert +kernel

private theorem exit2 (i : Value) :
    check (width (dst 2 i)) (data (dst 2 i)) (op 2 :: unwind 2)
      (spinOut 2 i) (span (src 2 i)) (raw (src 2 i))=true := by decide +revert +kernel

private theorem exit3 (i : Value) :
    check (width (dst 3 i)) (data (dst 3 i)) (op 3 :: unwind 3)
      (spinOut 3 i) (span (src 3 i)) (raw (src 3 i))=true := by decide +revert +kernel

private theorem exit4 (i : Value) :
    check (width (dst 4 i)) (data (dst 4 i)) (op 4 :: unwind 4)
      (spinOut 4 i) (span (src 4 i)) (raw (src 4 i))=true := by decide +revert +kernel

private theorem exit5 (i : Value) :
    check (width (dst 5 i)) (data (dst 5 i)) (op 5 :: unwind 5)
      (spinOut 5 i) (span (src 5 i)) (raw (src 5 i))=true := by decide +revert +kernel

private theorem exit6 (i : Value) :
    check (width (dst 6 i)) (data (dst 6 i)) (op 6 :: unwind 6)
      (spinOut 6 i) (span (src 6 i)) (raw (src 6 i))=true := by decide +revert +kernel

private theorem exit7 (i : Value) :
    check (width (dst 7 i)) (data (dst 7 i)) (op 7 :: unwind 7)
      (spinOut 7 i) (span (src 7 i)) (raw (src 7 i))=true := by decide +revert +kernel

private theorem exit8 (i : Value) :
    check (width (dst 8 i)) (data (dst 8 i)) (op 8 :: unwind 8)
      (spinOut 8 i) (span (src 8 i)) (raw (src 8 i))=true := by decide +revert +kernel

private theorem exit (a : Weight) (i : Value) :
    check (width (dst a i)) (data (dst a i)) (op a :: unwind a)
      (spinOut a i) (span (src a i)) (raw (src a i))=true := by
  rcases allWeights a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exit0 i
  · exact exit1 i
  · exact exit2 i
  · exact exit3 i
  · exact exit4 i
  · exact exit5 i
  · exact exit6 i
  · exact exit7 i
  · exact exit8 i

variable {a : Weight} {i : Value} {x y : Row}

private theorem middle (h : Held x (stage a y) (src a i)) :
    Stored (frame x 10) (batch (op a::unwind a) y)
      (span (src a i)) (raw (src a i)) :=
  Holly.route Toggle.guards.1 h (enter _)

theorem pin (h : Held x (stage a y) (src a i)) : run x 141 (-58)=bit a i := by
  have v := middle h
  have g : guard (op a)=true := by
    have u := safe a
    rw [List.all_cons,Bool.and_eq_true] at u
    exact u.1
  have z : Rule30.Packet.Has (frame x 10) (-19) 19 (op a) :=
    (Routing.Op.readied (shielded g) (y:=batch (unwind a) y) v.base).1
  obtain ⟨u,w,n,r⟩ := contact a i
  have c := Stride.sound (z.append v.word) w
  rw [u] at c
  rw [show 141=13*10+11 by decide,resume]
  exact (c _ n).symm.trans r

theorem cross (h : Held x (stage a y) (src a i)) : Held (frame x 18) y (dst a i) := by
  have g := Holly.route (safe a) (middle h) (exit a i)
  rwa [←frame_add,show (op a :: unwind a).length=8 by rfl] at g

end Rule30.TagRelay.Lens
