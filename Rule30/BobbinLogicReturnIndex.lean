import Rule30.BobbinLogicReturnAddress
import Rule30.ForwardLoomBobbinExactResume

/-! Wait for any number of complete page returns, then let one
generated high choose the entire subsequent binary source program.
The address is the placement of a single signal word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line)
open Energy (literal)
set_option Elab.async false

def armed (f : Table) (n k t : Nat) :=
  prefixAt f n k ++ Depth.digits (signal t) ++ after n k

def seed (f : Table) (n k m : Nat) := literal 0 (armed f n k (2*m))

theorem Idle.send0 {u : Tape} (h : Idle u) : send 0 u=⟨0,swap u⟩ := by
  rw [send,h.born,Energy.install]

theorem Idle.sendBack {u : Tape} (h : Idle u) : send 0 (swap u)=⟨0,u⟩ := by
  rw [send,h.twice,Energy.install]

theorem rotate {u v : Tape} (a : Idle u) (b : Idle v) (t : Nat) :
    turns ⟨0,u ++ Depth.digits (signal (t+2)) ++ v⟩ 2=
      ⟨0,u ++ Depth.digits (signal t) ++ v⟩ := by
  have once {x y z w : Tape} (e : send 0 x=⟨0,z⟩) (l : send 0 y=⟨0,w⟩) (j : Nat) :
      turn ⟨0,x++Depth.digits (signal (j+1))++y⟩=⟨0,z++Depth.digits (signal j)++w⟩ := by
    change send 0 (x++Depth.digits (Depth.lift (signal j))++y)=_
    rw [List.append_assoc,send.append,e,show (⟨0,z⟩ : State).write=0 by rfl,
      send.append,(Depth.decode _).1,show (⟨0,Depth.digits (signal j)⟩ : State).write=0 by rfl,l]
    simp [pre,List.append_assoc]
  rw [turns,turns,turns,once a.send0 b.send0,once a.sendBack b.sendBack]

theorem survived (f : Table) (n k t m : Nat) :
    turns ⟨0,armed f n k (t+2*m)⟩ (2*m)=⟨0,armed f n k t⟩ := by
  have h : Idle (prefixAt f n k) :=
    ((packet.idle _ _).append header.idle).append (cells.idle _ _)
  have g : Idle (after n k) := cells.idle _ _
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_comm (2*m) 2,turns.add]
    rw [armed,rotate h g]
    exact ih

theorem generated (f : Table) (n k m : Nat) :
    let w := seed f n k m
    read w (stamp w (2*m))=⟨0,chosen f n k⟩ := by
  dsimp only
  rw [Fifo.exact,seed,Energy.install]
  have h := survived f n k 0 m
  rw [Nat.zero_add] at h
  exact h

variable {n k : Nat}

theorem startAt (f : Table) (m : Nat) (e : k≤n) :
    let w := seed f n k m
    read w (stamp w (2*m+delay n))=f k := by
  have h := generated f n k m
  dsimp only at h ⊢
  rw [Fifo.exact] at h
  rw [Fifo.exact,turns.add,h,dispatch f e]

theorem branch (f : Table) (m : Nat) (e : k≤n) :
    (∃j,line source (seed f n k m) j=[]) ↔ drains (f k) := by
  have h := startAt f m e
  dsimp only at h
  rw [Fifo.exact] at h
  rw [Fifo.halt,Depth.drop _ (2*m+delay n),h]

abbrev Programs := Nat → Word

def targets (p : Programs) : Table := fun i => Exact.image (p i)

def entry (p : Programs) (n k m : Nat) :=
  stamp (seed (targets p) n k m) (2*m+delay n+1)

theorem execution (p : Programs) (m : Nat) (e : k≤n) (j : Nat) :
    phase (entry p n k m+j)=phase j ∧
      line source (seed (targets p) n k m) (entry p n k m+j)=line source (load (p k)) j := by
  have t := startAt (targets p) m e
  dsimp only at t
  apply Exact.after
  · rw [entry,stamp,←scan.write,←read,t]
    rfl
  rw [entry,stamp,produced,t]
  exact Exact.image.eq _

theorem arbitrary (p : Programs) (m : Nat) (e : k≤n) :
    (∃j,line source (seed (targets (fun i => code (p i))) n k m) j=[]) ↔
      ∃j,line source (p k) j=[] := by
  let a : Programs := fun i => code (p i)
  have q (j : Nat) := (execution a m e j).2
  rw [←Fifo.equivalent (p k)]
  constructor
  · rintro ⟨j,h⟩
    have z := blank _ _ (entry a n k m) h
    rw [Nat.add_comm] at z
    exact ⟨_,(q j).symm.trans z⟩
  rintro ⟨j,h⟩
  exact ⟨_,(q j).trans h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return
