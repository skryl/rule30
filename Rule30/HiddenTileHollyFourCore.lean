import Rule30.HiddenTileHollyTallyCount

/-! A moving four-bit store. Sixteen distinguishable phases recirculate
under one command. One more command picks out a single phase and
produces one of two ordinary Holly packets. -/
namespace Rule30.HiddenTile.Holly.Home.Four
open Ivy.Bud (check Stored)
open Two.Feedback.Control.Dense (Steps)
open Rule30.Packet (evolve)
open Recurrent (frame)
open Plan.Packed (join)

abbrev Nibble := Fin 16
def shiftBy (i : Nibble) (n : Nat) : Nibble := ⟨(i.val+n)%16,Nat.mod_lt _ (by decide)⟩
def classify (i : Nibble) : Value := if i=14 then 4 else 7
def span (i : Nibble) : Nat := [30,30,30,30,29,29,30,30,30,30,30,30,30,30,30,30][i.val]!
def shell (i : Nibble) : Nat := [464043647,477918066,747585023,1040861298,192239231,176798578,262391295,697745522,1039318655,1066824562,280182271,266225778,86234751,1022049138,872760831,224919666][i.val]!
def digits (i : Nibble) : Nibble := [6,9,1,14,4,10,0,13,7,8,2,12,5,11,3,15][i.val]!
def Store (x y : Row) (i : Nibble) : Prop := Stored x y (span i) (shell i)
def advance := [431285]
def readKey := [10809,327684,327684,327684,327684]
def holdKey := [52183]
private def passPlan (i : Nibble) : Steps := [
  [(30,"33313")],
  [(30,"33331")],
  [(30,"33331")],
  [(29,"33133")],
  [(29,"33331")],
  [(30,"33313")],
  [(30,"33331")],
  [(30,"33313")],
  [(30,"33313")],
  [(30,"33331")],
  [(30,"33331")],
  [(30,"33331")],
  [(30,"13333")],
  [(30,"33313")],
  [(30,"33331")],
  [(30,"13333")]][i.val]!
private def readPlan (i : Nibble) : Steps := [
  [(30,"33313"),(29,"33331"),(30,"33133"),(30,"33313"),(30,"13333")],
  [(30,"33331"),(30,"33313"),(30,"13333"),(30,"33313"),(28,"33133")],
  [(30,"33331"),(28,"33331"),(30,"33331"),(30,"33331"),(30,"33331")],
  [(29,"33133"),(30,"33331"),(27,"33331"),(29,"33331"),(30,"33331")],
  [(29,"33331"),(29,"33331"),(30,"33331"),(30,"33133"),(30,"1313311")],
  [(30,"33313"),(30,"33313"),(30,"33133"),(30,"33331"),(30,"33313")],
  [(30,"33331"),(30,"33133"),(30,"33313"),(30,"33313"),(30,"33331")],
  [(30,"33313"),(30,"33331"),(30,"33331"),(29,"33331"),(29,"33331")],
  [(30,"33313"),(29,"33313"),(29,"33313"),(29,"33313"),(29,"33133")],
  [(30,"33331"),(30,"33133"),(30,"33313"),(30,"33133"),(30,"13333")],
  [(30,"33331"),(30,"33313"),(29,"33313"),(30,"33133"),(30,"33331")],
  [(30,"33331"),(30,"13333"),(30,"33313"),(28,"33331"),(28,"33313")],
  [(30,"13333"),(29,"33313"),(30,"33331"),(28,"33331"),(29,"33331")],
  [(30,"33313"),(30,"33133"),(30,"33133"),(30,"33331"),(30,"33313")],
  [(30,"33331"),(30,"33331"),(30,"33331"),(29,"31333"),(30,"33313")],
  [(30,"13333"),(27,"33331"),(25,"33331"),(23,"33331"),(24,"33331")]][i.val]!

set_option maxRecDepth 6000
set_option maxHeartbeats 140000000

theorem advanceSafe : advance.all guard=true := by decide +kernel
theorem readSafe : readKey.all guard=true := by
  have h : guard 10809=true := by decide +kernel
  simp [readKey,h,Tally.guardSpin]
theorem holdSafe : holdKey.all guard=true := by decide +kernel

theorem passCheck (i : Nibble) :
    check (span (shiftBy i 1)) (shell (shiftBy i 1)) advance (passPlan i)
      (span i) (shell i)=true := by decide +revert +kernel

theorem readCheck (i : Nibble) :
    check (width (entry (classify i))) (data (entry (classify i))) readKey (readPlan i)
      (span i) (shell i)=true := by decide +revert +kernel

theorem kept (i : Value) (g : i=4 ∨ i=7) :
    check (width (entry i)) (data (entry i)) holdKey
      [(11,if i=4 then "33133" else "33331")]
      (width (entry i)) (data (entry i))=true := by
  rcases g with rfl|rfl <;> decide +kernel

def raw (i : Nibble) := evolve (join 1 19 431285 (shell i)) 1
theorem visible (i : Nibble) :
    28≤span i ∧ (raw i).testBit 19=(digits i).val.testBit 3 ∧
    (raw i).testBit 25=(digits i).val.testBit 2 ∧
    (raw i).testBit 37=(digits i).val.testBit 1 ∧
    (raw i).testBit 44=(digits i).val.testBit 0 := by decide +revert +kernel

theorem distinct (i j : Nibble) : digits i=digits j ↔ i=j := by decide +revert +kernel
def encode (u : Nibble) : Nibble := [6,2,10,14,4,12,0,8,9,1,5,13,11,7,3,15][u.val]!
theorem encoded (u : Nibble) : digits (encode u)=u := by decide +revert +kernel
theorem all (u : Nibble) : ∃i,digits i=u := ⟨encode u,encoded u⟩

variable {x y : Row} {i : Nibble} {v : Value}

theorem pass (g : Store x (batch advance y) i) : Store (frame x 1) y (shiftBy i 1) :=
  route advanceSafe g (passCheck i)

theorem read (g : Store x (batch readKey y) i) : Packet (frame x 5) y (classify i) :=
  route readSafe g (readCheck i)

theorem keep (h : v=4 ∨ v=7) (g : Packet x (batch holdKey y) v) :
    Packet (frame x 1) y v := route holdSafe g (kept v h)

theorem pins (g : Store x (batch advance y) i) :
    run x 1 1=(digits i).val.testBit 3 ∧ run x 1 7=(digits i).val.testBit 2 ∧
    run x 1 19=(digits i).val.testBit 1 ∧ run x 1 26=(digits i).val.testBit 0 := by
  obtain ⟨l,a,b,c,d⟩ := visible i
  have h : Rule30.Packet.Has x (-19) 19 431285 :=
    (Routing.Op.readied (shielded (q:=431285)
      (by have z:=advanceSafe;simpa [advance] using z)) (y:=y) g.base).1
  have m := (h.append g.word).after (m:=45) 1 (by omega)
  exact ⟨(m 19 (by decide)).symm.trans a,(m 25 (by decide)).symm.trans b,
    (m 37 (by decide)).symm.trans c,(m 44 (by decide)).symm.trans d⟩

end Rule30.HiddenTile.Holly.Home.Four
