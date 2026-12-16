import Rule30.CyclicScanBobbinCircuitRun

/-! A two-sweep wrapper. A whole zero run stays in one piece between the guards, and all five residues can occur in its left and right context. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

def zeros (k : Nat) : Tape := List.replicate k 0
def pulse (k : Nat) : Tape := List.replicate k 3

/-- Low words survive every pair of neutral sweeps in place. -/
def Low (u : Tape) := Runs 2 u u

theorem low_nil : Low [] := Runs.neutral _
theorem low_single (r : Digit) (h : r.val<3) : Low [r] := by
  revert h
  unfold Low
  change r.val<3 → ((send 0 [r]).write=0 ∧
    (send 0 (send 0 [r]).ones).write=0 ∧ (send 0 (send 0 [r]).ones).ones=[r])
  decide +revert +kernel

theorem Low.join {u v : Tape} (h : Low u) (g : Low v) : Low (u++v) := Runs.append h g

theorem Low.keep {u : Tape} (h : Low u) (n : Nat) : Runs (2*n) u u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ];exact ih.chain h

theorem low_zero (n : Nat) : Low (zeros n) := by
  induction n with
  | zero => exact low_nil
  | succ n ih =>
    rw [zeros,List.replicate_succ]
    exact (low_single 0 (by decide)).join ih

def pack (r : Digit) : Tape :=
  [[1,1,1,0,1,1],[2],[0],[1,0,1,1,1,1],[1,1,0,1,1,1]][r.val]!

def code (u : Tape) := u.flatMap pack

def Maps (a b : Tape) :=
  (send 1 a).write=1 ∧ send 0 (send 1 a).ones=⟨0,b⟩

theorem Maps.join {a b u v : Tape} (p : Maps a b) (q : Maps u v) :
    Maps (a++u) (b++v) := by
  rw [Maps,send.append,p.1]
  change (send 1 u).write=1 ∧ send 0 ((send 1 a).ones++(send 1 u).ones)=_
  rw [send.append,p.2,q.2]
  exact ⟨q.1,rfl⟩

theorem Maps.close {a b : Tape} (h : Maps a b) :
    Runs 2 ([3]++a++[3,3,3,3]) b := by
  have t : send 0 ([3]++a++[3,3,3,3])=⟨0,(send 1 a).ones⟩ := by
    rw [List.append_assoc,send.append,show send 0 [3]=⟨1,[]⟩ from rfl,pre.nil]
    change send 1 (a++[3,3,3,3])=_
    rw [send.append,h.1]
    simp only [pre,show send 1 [3,3,3,3]=⟨0,[]⟩ from rfl,List.append_nil]
  exact (Runs.step t).chain (Runs.step h.2)

theorem singleton (r : Digit) : Low (pack r) ∧ Maps (pack r) [r] := by
  let a := pack r
  change ((send 0 a).write=0 ∧ (send 0 (send 0 a).ones).write=0 ∧
    (send 0 (send 0 a).ones).ones=a) ∧ Maps a [r]
  dsimp only [a,Maps]
  decide +revert +kernel

theorem recode (u : Tape) : Low (code u) ∧ Maps (code u) u := by
  induction u with
  | nil => exact ⟨low_nil,rfl,rfl⟩
  | cons r u ih =>
    rw [code,List.flatMap_cons]
    exact ⟨(singleton r).1.join ih.1,(singleton r).2.join ih.2⟩


theorem span (q r z : Digit) (h : send q [r]=⟨q,[z]⟩) (i : Nat) :
    send q (List.replicate i r)=⟨q,List.replicate i z⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,show r::List.replicate i r=[r]++List.replicate i r from rfl,
      send.append,h]
    change pre [z] (send q (List.replicate i r))=_
    rw [ih,List.replicate_succ];rfl

theorem center (i : Nat) : Maps ([1,1,1]++zeros i++[1,1]) (zeros i) := by
  have a : send 1 ([1,1,1]++zeros i++[1,1])=
      ⟨1,[3,3,3]++List.replicate i 1++[3,3]⟩ := by
    rw [List.append_assoc,send.append,show send 1 [1,1,1]=⟨1,[3,3,3]⟩ from rfl]
    change pre _ (send 1 (zeros i++[1,1]))=_
    rw [send.append,zeros,span 1 0 1 rfl];rfl
  rw [Maps,a]
  refine ⟨rfl,?_⟩
  change send 0 ([3,3,3]++List.replicate i 1++[3,3])=_
  rw [List.append_assoc,send.append,show send 0 [3,3,3]=⟨3,[]⟩ from rfl,pre.nil]
  change send 3 (List.replicate i 1++[3,3])=_
  rw [send.append,span 3 1 0 rfl]
  change State.mk 0 (List.replicate i 0++[])=_
  rw [List.append_nil];rfl

theorem start (i : Nat) : Maps ([1]++zeros i++[1,1,1,1]) (pulse i) := by
  have a : send 1 ([1]++zeros i++[1,1,1,1])=
      ⟨1,[3]++List.replicate i 1++[3,3,3,3]⟩ := by
    rw [List.append_assoc,send.append,show send 1 [1]=⟨1,[3]⟩ from rfl]
    change pre _ (send 1 (zeros i++[1,1,1,1]))=_
    rw [send.append,zeros,span 1 0 1 rfl];rfl
  rw [Maps,a]
  refine ⟨rfl,?_⟩
  change send 0 ([3]++List.replicate i 1++[3,3,3,3])=_
  rw [List.append_assoc,send.append,show send 0 [3]=⟨1,[]⟩ from rfl,pre.nil]
  change send 1 (List.replicate i 1++[3,3,3,3])=_
  rw [send.append,span 1 1 3 rfl]
  change State.mk 0 (List.replicate i 3++[])=_
  rw [List.append_nil];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
