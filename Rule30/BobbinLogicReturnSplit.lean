import Rule30.BobbinLogicReturnSignal

/-! A single 3 partitions a stored program into two regions. Before
the cut each packet delivers its first arbitrary word. After the cut
it delivers its second. Both modes finish with the same cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
open Exact (passes)
set_option Elab.async false

def early : Tape := [1,1,1,1,1,1,1]
def late : Tape := [0,1,1,1,1,1,1]

theorem pass {u v : Tape} {n : Nat} (h : passes 1 n u v=true) :
    Sends (List.replicate n 1) u (List.replicate n 1) v := by
  induction n generalizing u with
  | zero =>
    rw [passes,beq_iff_eq] at h
    exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Exact.passes.cons] at h
    obtain ⟨a,b⟩ := ih h.2
    rw [List.replicate_succ,Sends,Action.act,Action.below,h.1,a,b]
    exact ⟨rfl,rfl⟩

def packet (u v : Tape) := body ⟨1,Exact.key 1 ⟨1,v⟩⟩ ⟨1,u⟩ false

theorem pairBody (x y : State) :
    Pair (body x y false) (body x y true) (Exact.key 1 x) (Exact.key 1 y) := by
  have h := (paired (key x)).join (paired (key y)).reverse
  rw [List.append_nil,List.nil_append] at h
  exact h

theorem left (u v : Tape) : Sends late (packet u v) late u := by
  have h := pairBody ⟨1,Exact.key 1 ⟨1,v⟩⟩ ⟨1,u⟩
  exact ((Sends.row h.1).thenRun (pass h.2.2.2)).thenRun (Sends.row (Exact.unlock 1 ⟨1,u⟩))

theorem right (u v : Tape) : Sends early (packet u v) early v := by
  have h := pairBody ⟨1,Exact.key 1 ⟨1,v⟩⟩ ⟨1,u⟩
  have k := (pass h.2.2.1).thenRun (Sends.row (Exact.unlock 1 ⟨1,Exact.key 1 ⟨1,v⟩⟩))
  exact k.thenRun (Sends.row (Exact.unlock 1 ⟨1,v⟩))

theorem pulse : Sends late [3] early [] := ⟨rfl,rfl⟩

theorem split {a b u v : Tape} (h : Sends late a late u) (g : Sends early b early v) :
    turns ⟨0,a++[3]++b⟩ 7=⟨1,u++v⟩ := by
  have q := (h.join pulse).join g
  rw [List.append_nil] at q
  have s := Scale.closes (p:=0) (q:=1) (a:=a++[3]++b) (i:=late) (by rw [q.1];rfl)
  rw [q.2] at s
  exact s

theorem packet.length (u v : Tape) :
    (packet u v).length =
      40*((key ⟨1,Exact.key 1 ⟨1,v⟩⟩).length+(key ⟨1,u⟩).length) := by
  have h := Return.length ⟨1,Exact.key 1 ⟨1,v⟩⟩ ⟨1,u⟩ false
  rw [page,List.append_assoc,List.length_append,show header.length=5 by rfl] at h
  exact Nat.add_left_cancel h

def Idle (a : Tape) := ∀i∈a,i=0 ∨ i=1 ∨ i=2

theorem Idle.append {a b : Tape} (h : Idle a) (g : Idle b) : Idle (a++b) := by
  intro i e
  exact (List.mem_append.mp e).elim (h i) (g i)

theorem packet.idle (u v : Tape) : Idle (packet u v) := by
  have f (b : Bool) (w : Word) : Idle (bank b w) := by
    induction w with
    | nil => simp [Idle,bank]
    | cons x w h =>
      rw [bank,List.flatMap_cons,←bank]
      refine Idle.append ?_ h
      have g (a : Tape) (e : a.all (fun d => d==0 || d==1 || d==2)=true) : Idle a := by
        rw [List.all_eq_true] at e
        intro i m
        simpa [or_assoc] using e i m
      apply g
      cases x <;> cases b <;> decide +kernel
  exact (f _ _).append (f _ _)

theorem Idle.born {a : Tape} (h : Idle a) : children a=Energy.literal 0 (swap a) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have e := h i (List.mem_cons_self ..)
    have g := ih (fun j l => h j (List.mem_cons_of_mem i l))
    have m : birth i=Gate.slot (if i=1 then 2 else if i=2 then 1 else i) := by
      rcases e with rfl|rfl|rfl <;> rfl
    simp only [children,Energy.literal,swap,List.map_cons,List.flatMap_cons,
      List.append_assoc,m] at g ⊢
    rw [g]

theorem Idle.twice {a : Tape} (h : Idle a) : children (swap a)=Energy.literal 0 a := by
  have e : Idle (swap a) := by
    intro i l
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp l
    rcases h j m with rfl|rfl|rfl <;> decide
  let f (i : Digit) : Digit := if i=1 then 2 else if i=2 then 1 else i
  have t : f ∘ f=id := funext (by decide)
  rw [e.born,swap,swap,List.map_map,t,List.map_id]

theorem Idle.returns {a : Tape} (h : Idle a) (k : Nat) :
    let w := Energy.literal 0 a
    line source w (stamp w (2*k))=w ∧ phase (stamp w (2*k))=0 := by
  dsimp only
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let w := Energy.literal 0 a
    have step {t : Nat} {u : Tape} (v : line source w (stamp w t)=Energy.literal 0 u)
        (c : phase (stamp w t)=0) :
        line source w (stamp w (t+1))=children u ∧ phase (stamp w (t+1))=0 := by
      have e : read w (stamp w t)=⟨0,u⟩ := by rw [read,c,v,Energy.install]
      rw [stamp,produced,e,←scan.write,←read,e]
      exact ⟨rfl,rfl⟩
    have m := step (t:=2*k) ih.1 ih.2
    rw [h.born] at m
    have q := step (t:=2*k+1) m.1 m.2
    rw [h.twice] at q
    rw [Nat.mul_succ]
    exact q

end Rule30.ForwardLoom.Bobbin.Fifo.Return
