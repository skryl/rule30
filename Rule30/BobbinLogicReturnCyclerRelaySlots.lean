import Rule30.BobbinLogicReturnCyclerRelaySensor

/-! The two instruction choices need no variable-width fields.
Eleven highs are common. Every other instruction high is a positive
copy of a single bit. Register slots are independent positive inputs
with fixed positions in both layouts. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

abbrev Pin := Digit × Bool

def positions : List Nat := [1,3,4,23,32,36,50,53,55,58,65]
def lhs (b : Bool) : List Pin := (guardL true).map (fun d => (d,b))
def rhs (b : Bool) : List Pin :=
  (guardR true).zipIdx.map (fun x => (x.1,positions.contains x.2 || b))
def operand (xs : Word) : List Pin := xs.map (fun x => (0,x))
def field (s : Pin) := if s.2 then Gate.slot s.1 else [false,false,false,false,false]
def highs (pins : List Pin) := pins.flatMap (fun x => if x.2 then [x.1] else [])

theorem subsequence (b : Bool) :
    highs (lhs b)=guardL b ∧ highs (rhs b)=guardR b := by
  cases b <;> decide +kernel

theorem geometry (b : Bool) :
    (lhs b).length=151 ∧ (rhs b).length=174 := by
  cases b <;> exact ⟨rfl,rfl⟩

def total (xs : Word) := (xs.filter (·==true)).length

theorem units (xs : Word) : highs (operand xs)=Reel.ticks 0 (total xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simpa [highs,operand,total] using ih
    · rw [show total (true::xs)=total xs+1 by simp [total]]
      change [0]++highs (operand xs)=[0]++Reel.ticks 0 (total xs)
      rw [ih]

theorem layout (pins : List Pin) (w : Tape) :
    scan 0 (pins.flatMap field ++ Energy.literal 0 w)=⟨0,highs pins ++ w⟩ := by
  induction pins with
  | nil => exact Energy.install 0 w
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc,scan.append]
    have h : scan 0 (field x)=⟨0,if x.2 then [x.1] else []⟩ := by
      rcases x with ⟨d,b⟩
      cases b
      · rfl
      · exact Gate.slot.scanAt d
    rw [h]
    change pre _ (scan 0 (xs.flatMap field ++ Energy.literal 0 w))=_
    rw [ih,highs,highs,List.flatMap_cons,List.append_assoc]
    rfl

def pins (b : Bool) (xs : Word) := lhs b++operand xs++rhs b
def raw (b : Bool) (xs : Word) (k : Nat) (f : Answer) : Word :=
  (pins b xs).flatMap field ++ Energy.literal 0 (install k (stage f))

theorem loaded (b : Bool) (xs : Word) (k : Nat) (f : Answer) :
    scan 0 (raw b xs k f)=⟨0,data b (total xs)++install k (stage f)⟩ := by
  have h (s t : List Pin) : highs (s++t)=highs s++highs t := List.flatMap_append
  rw [raw,layout,pins,h,h,(subsequence b).1,(subsequence b).2,units]
  rfl

theorem width (b : Bool) (xs : Word) (k : Nat) (f : Answer) :
    (raw b xs k f).length=5*(325+xs.length+(install k (stage f)).length) := by
  have h (v : List Pin) : (v.flatMap field).length=5*v.length := by
    induction v with
    | nil => rfl
    | cons x xs ih =>
      have a : (field x).length=5 := by rcases x with ⟨d,b⟩; cases b <;> rfl
      rw [List.flatMap_cons,List.length_append,a,ih,List.length_cons]
      omega
  rw [raw,List.length_append,h,pins,List.length_append,List.length_append,
    (geometry b).1,(geometry b).2,operand,List.length_map,Energy.size,
    show (0 : Digit).val=0 from rfl]
  omega

theorem rawBit (b : Bool) (xs : Word) (k : Nat) (f : Answer) :
    let w := raw b xs k f
    (line source w (stamp w (6*k+10))).reverse[2]? =
      some (f b (phase (count b k (total xs)))) := by
  dsimp only
  have h := bit b k (total xs) f
  dsimp only at h
  rw [show 6*k+10=(6*k+9)+1 by rfl,stamp,produced,Fifo.exact,input,Energy.install] at h
  rw [show 6*k+10=(6*k+9)+1 by rfl,stamp,produced,Fifo.exact,loaded]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay
