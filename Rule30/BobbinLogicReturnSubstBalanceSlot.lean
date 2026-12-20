import Rule30.BobbinLogicReturnSubstBalanceCycle
import Rule30.BobbinLogicEnergyResult

/-!
The common data clock also stores a one-high mode bit. That bit
becomes a pure choice of write cursor at the checkpoint. All the
balanced data and all the program highs are identical in both modes.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def slot (b : Bool) : Tape := if b then [1] else []
def quiet (n : Nat) := Drift.flat n ++ [1]

theorem flip (b : Bool) (n : Nat) :
    Sends (quiet n ++ [0]) (slot b) (quiet n ++ [select b]) [] := by
  cases b
  · exact Sends.empty _
  have a : Sends (Drift.flat n) [1] (Drift.flat n) [1] := Drift.hold n 1
  have f : Sends [1] [1] [1] [3] := ⟨rfl,rfl⟩
  have g : Sends [0] [3] [1] [] := ⟨rfl,rfl⟩
  exact (a.thenRun f).thenRun g

def arm (s z : Tape) (n : Nat) := Drift.convert s (quiet n ++ [0]) z
def endcap (t : Tape) (n : Nat) := Drift.convert (quiet n) t []

theorem turnBit {t : Tape} {n : Nat} (h : t.length=n+1)
    (i : Digit) (z : Tape) (b : Bool) :
    Sends (i::t) (arm (i::t) z n ++ slot b ++ endcap t n) (t ++ [select b]) z := by
  have l : (quiet n).length=n+1 := by simp [quiet,Drift.flat]
  have a : Sends (i::t) (arm (i::t) z n) (quiet n ++ [0]) z :=
    Drift.realizes _ _ _ (by simp [h,l])
  have c : Sends (quiet n) (endcap t n) t [] := Drift.realizes _ _ _ (l.trans h.symm)
  have d := (a.join (flip b n)).join (c.thenRun (Sends.empty [select b]))
  rw [List.append_nil,List.append_nil] at d
  exact d

def lead (z : Tape) (w : Word) := row (spacer []) w ++ arm write z 20
def post := endcap write.tail 20
def field (z : Tape) (w : Word) (b : Bool) := lead z w ++ slot b ++ post

theorem checkpoint (z : Tape) (w : Word) (b : Bool) :
    turns ⟨1,field z w b⟩ 22=⟨select b,binary (layer w)++z⟩ := by
  have a : Sends write (arm write z 20 ++ slot b ++ post)
      (write.tail ++ [select b]) z := turnBit (t:=write.tail) rfl 1 z b
  have g := (encode w).join a
  have h : field z w b=row (spacer []) w ++ (arm write z 20 ++ slot b ++ post) := by
    simp [field,lead,List.append_assoc]
  rw [h,show 22=write.length from rfl,Fifo.Scale.closes (q:=select b)
      (by rw [g.1];rfl),g.2]

def left (z : Tape) (w : Word) := Energy.literal 0 (lead z w) ++ [false]
def right := [false,false,false] ++ Energy.literal 1 post
def input (z : Tape) (w : Word) (b : Bool) := left z w ++ b::right

theorem installed (z : Tape) (w : Word) (b : Bool) :
    scan 0 (input z w b)=⟨1,field z w b⟩ := by
  have c : scan 0 [false,b,false,false,false]=⟨0,slot b⟩ := by cases b <;> rfl
  have e : input z w b=Energy.literal 0 (lead z w) ++
      ([false,b,false,false,false] ++ Energy.literal 1 post) := by
    rw [input,left,List.append_assoc]
    rfl
  rw [e,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,c]
  change pre _ (pre _ (scan 0 (Energy.literal 1 _)))=_
  rw [Energy.install,field,List.append_assoc]
  rfl

theorem balanced (z : Tape) (w : Word) (b : Bool) :
    let t := input z w b
    read t (stamp t 22)=⟨select b,binary (layer w)++z⟩ := by
  dsimp only
  rw [Fifo.exact,installed,checkpoint]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
