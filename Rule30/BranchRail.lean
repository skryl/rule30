import Rule30.Polynomial

/-!
A finite chain of scheduled tests. Each previous answer is the physical
register of the next test. Only the timings, commands and the final
continuation enter the prefix compiler. Bits are listed nearest first.
-/
namespace Rule30.BranchRail
open Packet Channel Countdown CountRail
open Preload (Bits Before sample plan Scheduled)
open Weighted (Op Q cells)

def flag (b : Bool) : Q := if b then 1 else 0

structure Stage where
  ops : List Op
  slot : Nat
  result : Bool → Bool
  finish : ∀ b, Square.finish ops (flag b) = 2
  timing : ∀ b, if result b then 32*slot+3 ≤ beats ops (flag b)
    else beats ops (flag b) = 32*slot

def block (u : List Op) (v : Bits) (i : Nat) :=
  if i < cells u+40 then back (u.map token) i
  else if i < cells u+67 then header.testBit (cells u+66-i)
  else v (i-(cells u+67))

def room (u : List Op) := cells u+67

variable {x : Row} {j : Int} {b : Bool} {u : List Op} {v : Bits} {n : Nat}

theorem unpack (h : Before x j (room u+n) (block u v))
    (q : Has x j 16 (trit.state (flag b))) :
    let a := j-↑(room u)
    Loaded x a (flag b) u ∧ Before x a n v := by
  dsimp only
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have e := h (cells u+66-i) (by unfold room; omega)
    rw [block,if_neg (by omega),if_pos (by omega),
      show cells u+66-(cells u+66-i)=i by omega] at e
    rw [← e]
    congr 1
    unfold room
    omega
  · intro i hi
    have e := h (cells u+(39-i)) (by unfold room; omega)
    have t := back_append (u.map token) [] (39-i)
    rw [List.append_nil,width_sum] at t
    rw [block,if_pos (by omega),t] at e
    have same : ∀ k : Fin 40, guard.testBit k.val = back [] (39-k.val) := by decide +kernel
    rw [show guard.testBit i = back [] (39-i) from same ⟨i,hi⟩,← e]
    congr 1
    unfold room
    omega
  · rw [show j-↑(room u)+27+40+↑(cells u) = j by unfold room; omega]
    refine ⟨Preload.Before.tape _ ?_,q⟩
    intro i hi
    rw [width_sum] at hi
    have e := h i (by unfold room; omega)
    rwa [block,if_pos (by omega)] at e
  · intro i hi
    have e := h (room u+i) (by omega)
    rw [block,if_neg (by unfold room; omega),if_neg (by unfold room; omega),
      show room u+i-(cells u+67)=i by unfold room; omega] at e
    rw [← e]
    congr 1
    omega

def duration (s : Stage) := tick s.slot
def shift (s : Stage) : Int := ↑(duration s) - ↑(room s.ops)

theorem advance (s : Stage)
    (h : Before x j (room s.ops+n) (block s.ops (plan (sample s.slot) v)))
    (q : Has x j 16 (trit.state (flag b))) :
    let y := run x (duration s)
    let k := j+shift s
    Before y k n v ∧ Has y k 16 (trit.state (flag (s.result b))) := by
  obtain ⟨loaded,prior⟩ := unpack h q
  have gap := s.timing b
  have done := s.finish b
  let a := j-↑(room s.ops)
  have sched : Scheduled x a (sample s.slot) := by
    intro i hi
    unfold sample at hi
    split at gap
    · exact loaded.trace i (by omega)
    · exact loaded.extended done _ gap i hi
  have more := prior.execute sched
  dsimp only
  rw [show j+shift s=a+↑(duration s) by unfold shift a; omega,
    show duration s = 12*(32*s.slot+3) by unfold duration tick; omega]
  refine ⟨more,?_⟩
  unfold flag
  split at gap
  · rename_i e
    rw [if_pos e]
    have z := loaded.trace (32*s.slot+3) gap
    rw [Countdown.cycle] at z
    exact z.replace (by decide) slow
  · rename_i e
    rw [if_neg e]
    exact loaded.final done s.slot gap

/-- The last instruction may be followed by any ordinary packet tape. -/
def width (last : List Token) : List Stage → Nat
  | [] => span last+24
  | s::rest => room s.ops+width last rest

def code (last : List Token) : List Stage → Bits
  | [] => back last
  | s::rest => block s.ops (plan (sample s.slot) (code last rest))

def elapsed : List Stage → Nat
  | [] => 0
  | s::rest => duration s+elapsed rest

def movement : List Stage → Int
  | [] => 0
  | s::rest => shift s+movement rest

def answer (stages : List Stage) (b : Bool) :=
  stages.foldl (fun a s => s.result a) b

structure ReadyAt (x : Row) (j : Int) (b : Bool) (stages : List Stage)
    (last : List Token) : Prop where
  left : Before x j (width last stages) (code last stages)
  reg : Has x j 16 (trit.state (flag b))

variable {stages : List Stage} {last : List Token}

theorem ReadyAt.next {s : Stage} (h : ReadyAt x j b (s::stages) last) :
    ReadyAt (run x (duration s)) (j+shift s) (s.result b) stages last := by
  obtain ⟨l,r⟩ := advance (n:=width last stages) (v:=code last stages) s h.left h.reg
  exact ⟨l,r⟩

theorem checkpoint (u v : List Stage) (h : ReadyAt x j b (u++v) last) :
    ReadyAt (run x (elapsed u)) (j+movement u) (answer u b) v last := by
  induction u generalizing x j b with
  | nil => simpa [elapsed,movement,run,answer] using h
  | cons s u ih =>
    rw [List.cons_append] at h
    rw [elapsed,movement,run_add,← Int.add_assoc]
    exact ih h.next

def seed (stages : List Stage) (last : List Token) (b : Bool) : Row := fun j =>
  if j < -↑(width last stages) then false
  else if j < 0 then code last stages (-1-j).toNat
  else if j < 16 then (trit.state (flag b)).testBit j.toNat else false

theorem finite (stages : List Stage) (last : List Token) (b : Bool) :
    (∀ j < -(↑(width last stages):Int), seed stages last b j = false) ∧
    ∀ j ≥ 16, seed stages last b j = false := by
  constructor
  · intro j lt
    rw [seed,if_pos lt]
  · intro j hi
    simp [seed,show ¬j< -(↑(width last stages):Int) by omega,show ¬j<0 by omega,show ¬j<16 by omega]

theorem prepared (stages : List Stage) (last : List Token) (b : Bool) :
    ReadyAt (seed stages last b) 0 b stages last := by
  constructor
  · intro i hi
    rw [seed,if_neg (by omega),if_pos (by omega),
      show ((-1:Int)-(0-1-↑i)).toNat = i by omega]
  · intro i hi
    rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by omega),Int.zero_add,show (↑i:Int).toNat = i from rfl]

theorem run_program (stages : List Stage) (last : List Token) (b : Bool) :
    Ready (run (seed stages last b) (elapsed stages)) (movement stages)
      (reg (flag (answer stages b))) last := by
  have p := checkpoint stages [] (prepared (stages++[]) last b)
  rw [List.append_nil,Int.zero_add] at p
  exact ⟨p.left.tape last,p.reg⟩

theorem read (u v : List Stage) (last : List Token) (b : Bool) :
    run (seed (u++v) last b) (elapsed u) (movement u+8) = answer u b := by
  have hit := (checkpoint u v (prepared (u++v) last b)).reg 8 (by decide)
  rw [Int.zero_add] at hit
  exact hit.symm.trans (by cases answer u b <;> rfl)

end Rule30.BranchRail
