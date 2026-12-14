import Rule30.Quad.Port

/-!
A programmable test on a four-state register. At a fixed time,
the packet is decoded into the same format and the full continuation
to its left is ready. Only a finite number of cells are required for
any finite continuation. Right-hand cells beyond the register are free.
-/
namespace Rule30.Quad
open Packet Channel
open Countdown (header edge)
open Preload (Bits Before plan)

structure Stage where
  ops : List Op
  turns : Nat
  key : Q
  route : Q → Option Q
  timing : ∀ q, Hits turns (beats q ops) (finish q ops) (route q)

def block (u : List Op) (v : Bits) (i : Nat) :=
  if i < cells u+40 then back (tokens u) i
  else if i < cells u+67 then header.testBit (cells u+66-i)
  else v (i-(cells u+67))

def box (u : List Op) := cells u+67

variable {x : Row} {j : Int} {q : Q} {u : List Op} {v : Bits} {n : Nat}

theorem unpack (h : Before x j (box u+n) (block u v)) (r : Register x j q) :
    Loaded x (j-↑(box u)) q u ∧ Before x (j-↑(box u)) n v := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have e := h (cells u+66-i) (by unfold box;omega)
    rw [block,if_neg (by omega),if_pos (by omega),show cells u+66-(cells u+66-i)=i by omega] at e
    rw [←e]
    congr 1
    unfold box
    omega
  · intro i hi
    have e := h (cells u+(39-i)) (by unfold box;omega)
    have t := back_append (tokens u) [] (39-i)
    rw [List.append_nil,show span (tokens u)=cells u by rfl] at t
    rw [block,if_pos (by omega),t] at e
    have same : ∀ k : Fin 40, CountRail.guard.testBit k.val = back [] (39-k.val) :=
      by decide +kernel
    rw [show CountRail.guard.testBit i = back [] (39-i) from same ⟨i,hi⟩,←e]
    congr 1
    unfold box
    omega
  · rw [show j-↑(box u)+27+40+↑(cells u)=j by unfold box;omega]
    refine ⟨Preload.Before.tape _ ?_,r⟩
    intro i hi
    rw [show span (tokens u)=cells u by rfl] at hi
    have e := h i (by unfold box;omega)
    rwa [block,if_pos (by omega)] at e
  · intro i hi
    have e := h (box u+i) (by omega)
    rw [block,if_neg (by unfold box;omega),if_neg (by unfold box;omega),
      show box u+i-(cells u+67)=i by unfold box;omega] at e
    rw [←e]
    congr 1
    omega

namespace Stage

def value (s : Stage) (q : Q) := dest (s.route q)
def result (s : Stage) (q : Q) := mix s.key (s.value q)
def room (s : Stage) := box s.ops + 326
def delay (s : Stage) := 12*launch s.turns + 156
def atPort (s : Stage) : Int := ↑s.delay - ↑s.room
def duration (s : Stage) := s.delay + 72
def shift (s : Stage) : Int := s.atPort + 72
def load (s : Stage) (v : Bits) := block s.ops (plan (launch s.turns) (emit s.key v))

theorem meet (s : Stage) (h : Before x j (s.room+n) (s.load v)) (r : Register x j q) :
    Port (run x s.delay) (j+s.atPort) n v s.key (s.value q) := by
  rw [room,Nat.add_assoc,load] at h
  obtain ⟨a,b⟩ := unpack h r
  obtain ⟨sched,out⟩ := a.depart (s.timing q)
  have y := receive out (b.execute sched)
  rw [←run_add,show edge (j-↑(box s.ops)) (launch s.turns)-326+156=
    j+s.atPort by unfold edge atPort room delay;omega] at y
  exact ⟨y.1,y.2⟩

theorem advance (s : Stage) (h : Before x j (s.room+n) (s.load v)) (r : Register x j q) :
    Before (run x s.duration) (j+s.shift) n v ∧
    Register (run x s.duration) (j+s.shift) (s.result q) := by
  rw [duration,shift,run_add,←Int.add_assoc]
  exact (s.meet h r).run

theorem alter (s : Stage) (h : Before x j (s.room+n) (s.load v)) (r : Register x j q)
    (t : Q) :
    let y := run (edit (run x s.delay) (j+s.atPort) s.key t) 72
    Before y (j+s.shift) n v ∧ Register y (j+s.shift) (mix t (s.value q)) := by
  dsimp only
  rw [shift,←Int.add_assoc]
  exact ((s.meet h r).change t).run

end Stage
end Rule30.Quad
