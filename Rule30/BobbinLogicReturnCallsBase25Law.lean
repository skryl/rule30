import Rule30.BobbinLogicReturnCallsBase25Pair
import Rule30.BobbinLogicReturnCallsAgesDirectFold

/-! A local test that allows different phase histories and sweep
counts on each branch. When the second stack is empty it imposes
no separate conditions on the two halves of the controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open Action (rep)
open Drift (Sends)
open Tail (Program)
open Ages.Fold (SendsTo exactPath)
set_option Elab.async false
set_option maxRecDepth 20000

structure Trace where
  a : Tape
  x : Tape
  p : Tape
  e : Tape

def trace (m : Mode) (q n : Nat) : Trace :=
  ⟨input m q,output m q,passive m q n,exit m q⟩

def Reads (t : Trace) : Mode → Prop
  | none => t.a=t.x
  | some b => Sends t.a (rep block (weight b)) t.x [] ∧
      Sends t.x (rep block 25) t.x block

def Writes (t : Trace) (empty : Bool) (m : Mode) (n : Nat) (c v : Program) :=
  if empty then SendsTo t.x (c.middle++c.last) t.e (v.middle++v.last)
  else SendsTo t.x c.middle t.p v.middle ∧
    Sends t.p [2] t.p (spare m n 1) ∧ SendsTo t.p c.last t.e v.last

def Law (t : Trace) (empty : Bool) (m : Mode) (n : Nat) (c v : Program) :=
  t.a≠[] ∧ 0::t.e=t.a++[0] ∧ Reads t m ∧ Writes t empty m n c v

variable {t : Trace} {e : Bool} {m : Mode} {n : Nat} {c v : Program}

theorem readable (m : Mode) (q n : Nat) : Reads (trace m q n) m := by
  cases m with
  | none => rfl
  | some b =>
    have u := ((head b).thenRun (Sends.empty (wait q))).thenRun (Sends.empty [1])
    exact ⟨u,group b q⟩

theorem certified {q : Nat} {k : Mode → Nat} {f : Mode → Program}
    (h : Works q k c f) (e : Bool) (m : Mode) :
    Law (trace m q (k m)) e m (k m) c (f m) := by
  have g : input m q≠[] := by
    intro j
    have r := size m q
    rw [j,List.length_nil,duration] at r
    omega
  refine ⟨g,closed m q,readable m q _,?_⟩
  obtain ⟨a,b⟩ := h m
  cases e
  · exact ⟨exactPath a,push m q (k m) 1,exactPath b⟩
  exact exactPath (a.join b)

theorem Reads.apply (h : Reads t m) (x : Nat) :
    Sends t.a (rep block (count m x)) t.x (rep block (if m.isSome then x else 0)) := by
  cases m with
  | none =>
    have j : t.a=t.x := h
    rw [j]
    exact Sends.empty _
  | some b =>
    obtain ⟨a,d⟩ := h
    rw [count,Nat.add_comm,Action.rep.add,Action.rep.mul]
    exact a.join (Scale.copies d x)

theorem copies (h : Sends t.p [2] t.p (spare m n 1)) (y : Nat) :
    Sends t.p (Reel.ticks 2 y) t.p (spare m n y) := by
  cases m with
  | none => exact Scale.copies (show Sends t.p [2] t.p block from h) y
  | some b =>
    rw [spare,Nat.mul_one] at h
    rw [spare,Reel.ticks,Reel.ticks,Action.rep.mul]
    exact Scale.copies h y

theorem Writes.apply (h : Writes t e m n c v) (y : Nat) (u : e=true → y=0) :
    SendsTo t.x (c.middle++Reel.ticks 2 y++c.last) t.e (v.middle++spare m n y++v.last) := by
  cases e
  · obtain ⟨a,b,d⟩ := h
    exact (a.join (exactPath (copies b y))).join d
  have j : spare m n 0=[] := by cases m <;> simp [spare,Reel.ticks,rep]
  rw [u rfl,j,show Reel.ticks 2 0=[] by rfl,List.append_nil,List.append_nil]
  exact h

/-- Checkpoints are one ordinary sweep after the indicated cut. This
allows equality after one sweep instead of literal controller equality. -/
theorem Law.run (h : Law t e m n c v) (x y : Nat) (u : e=true → y=0) :
    turns (turn (loaded c (count m x) y)) t.a.length =
      turn ⟨0,rep block (if m.isSome then x else 0) ++ v.middle ++
        spare m n y ++ v.last⟩ := by
  obtain ⟨_,z,r,w⟩ := h
  have j := (exactPath (r.apply x)).join (w.apply y u)
  simp only [←List.append_assoc] at j
  have k := Scale.closes (p:=0) (q:=0) (i:=t.a)
    (a:=rep block (count m x) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [j.1];exact z)
  rw [Ages.Fold.folded]
  exact (congrArg turn k).trans (j.2.every 0)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
