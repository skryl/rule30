import Rule30.BobbinLogicReturnCyclerRelayValues

/-! A trailing label reports the selected mode forever. The read is the
second bit from the rear of each binary sweep, without parsing the bank.
This is a sweep-indexed source observation, not a stationary Rule 30 alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
open Action (act below)
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 16000

def tag (b : Bool) : Tape := if b then [4] else [1]
def flag (j : Nat) (b : Bool) := ticks 1 (if b then j else 0) ++ tag b
def tagged (k n : Nat) (v : List Register) := tape k n (issue tag v)

theorem nextTag (j : Nat) (b : Bool) :
    Sends frame (flag j b) frame (flag (j+1) b) := by
  cases b
  · exact ⟨rfl,rfl⟩
  · change Sends frame (ticks 1 j ++ [4]) frame (ticks 1 (j+1) ++ [4])
    rw [Reel.ticks_add,List.append_assoc]
    exact (constant j).join (show Sends frame [4] frame [1,4] from ⟨rfl,rfl⟩)

theorem runTagged (b : Bool) (v : List Register) (j : Nat) :
    turns ⟨4,bank 0 b v ++ tag b⟩ (3*j)=⟨4,bank j b v ++ flag j b⟩ := by
  induction j with
  | zero => cases b <;> rfl
  | succ j ih =>
    rw [Nat.mul_succ,turns.add,ih]
    have h := ((bump 0 j).join (step b j v)).join (nextTag j b)
    have g := Scale.closes (p:=4) (q:=4) (i:=frame) (a:=bank j b v ++ flag j b)
      (by rw [bank,h.1];rfl)
    rw [bank,h.2] at g
    exact g

variable {k n : Nat} {b : Bool}

theorem taggedOrbit (h : Hits k n b) (v : List Register) (j : Nat) :
    let w := tagged k n v
    Fifo.read w (stamp w (6*k+42+3*j))=⟨4,bank j b v ++ flag j b⟩ := by
  dsimp only
  rw [Fifo.exact,tagged,tape,Energy.install,turns.add,show 6*k+42=time k+1 from rfl,
    turns,selected h,openBank,runTagged]

theorem afterFlag (j : Nat) (b : Bool) (x : Nat) : counts (flag j b) x=[] := by
  rw [flag,run]
  cases b <;> rfl

theorem taggedValues (h : Hits k n b) (v : List Register) (j : Nat) :
    let w := tagged k n v
    values (Fifo.read w (stamp w (6*k+42+3*j))).ones =
      v.map (fun a => a.value+a.rate b*j) := by
  have f (u : Tape) (x : Nat) : counts (u++flag j b) x=counts u x := by
    induction u generalizing x with
    | nil => exact afterFlag j b x
    | cons d u ih =>
      rw [List.cons_append,counts,counts,ih,ih]
  dsimp only
  rw [taggedOrbit h,←parse v b j]
  simp only [values,f]

theorem cut {u s t : Tape} (h : act u (s++t)=s++t) : act u s=s := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih =>
    rw [List.cons_append,act,List.cons.injEq] at h
    rw [act,h.1,ih h.2]

theorem small : ∀ (x : Bool) (r : Fin 3),
    let u := ticks 4 r.val
    let z := (children (below (tag x) u)).reverse
    4::act (tag x) u = u++[4] ∧ 1<z.length ∧ z[1]?=some (x && r==0) := by
  decide +kernel

theorem signal (h : Hits k n b) (v : List Register) (j : Nat) (r : Fin 3) :
    let w := tagged k n v
    (line source w (stamp w (6*k+42+3*j+r.val+1))).reverse[1]? =
      some (b && r==0) := by
  let u := bank j b v ++ ticks 1 (if b then j else 0)
  have a : act u frame=frame :=
    (((bump 0 j).join (step b j v)).join (constant _)).1
  have z : frame=ticks 4 r.val++ticks 4 (3-r.val) :=
    (show ∀i : Fin 3,frame=ticks 4 i.val++ticks 4 (3-i.val) by decide) r
  rw [z] at a
  obtain ⟨l,g,f⟩ := small b r
  have c := Scale.joined (cut a) l
  rw [Reel.ticks_size] at c
  have e := taggedOrbit h v j
  dsimp only at e ⊢
  rw [Fifo.exact,flag,←List.append_assoc] at e
  rw [stamp,produced,Fifo.exact,turns.add,e,c,children,List.flatMap_append,
    List.reverse_append,List.getElem?_append_left]
  · exact f
  · exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
