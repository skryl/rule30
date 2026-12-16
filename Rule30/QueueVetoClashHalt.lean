import Rule30.QueueVetoClashLayers

/-! After five sweeps, exactly twenty high positions per unequal
pair survive forever. On equality the queue exhausts. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open ForwardLoom.Bobbin.Fifo (drains)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin.Fifo.Clash (bit)

def records (ps : Pairs) := tags (bank ps)
def input (ps : Pairs) := load (records ps)
def current (ps : Pairs) := Compare.Board.current (input ps)
def Stops (ps : Pairs) := ∃t,(current ps t).tape=[]

variable (ps : Pairs)

theorem recordsLength : (records ps).length=15480*ps.length+544 := by
  have h (w : Word) : (w.flatMap bit).length=6*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (bit a).length=6 by cases a <;> rfl];omega
  rw [records,tags,List.length_append,h,bankLength,
    show ForwardLoom.Bobbin.Fifo.Depth.tail.length=4 from rfl]
  omega

theorem inputLength : (input ps).length=77400*ps.length+2721 := by
  rw [input,ForwardLoom.Bobbin.Fifo.load.length,recordsLength];omega

theorem loaded : turns (scan 0 (input ps)) 2=⟨0,nums (bank ps)⟩ := by
  rw [input,ForwardLoom.Bobbin.Fifo.transduction]
  exact ForwardLoom.Bobbin.Fifo.Clash.program _

theorem generations :
    turns (scan 0 (input ps)) 3=⟨0,second ps⟩ ∧
    turns (scan 0 (input ps)) 4=⟨0,third ps⟩ ∧
    turns (scan 0 (input ps)) 5=⟨0,many 2 (20*bad ps)⟩ := by
  have a : turns (scan 0 (input ps)) 3=⟨0,second ps⟩ := by
    rw [turns,loaded];exact (release ps).run
  have b : turns (scan 0 (input ps)) 4=⟨0,third ps⟩ := by
    rw [turns,a];exact thirdStep ps
  refine ⟨a,b,?_⟩
  rw [turns,b]
  have h := ((runOn (20*bad ps)).1.append (quietTwo (1+9*(ps.length-bad ps)))).run
  rw [List.append_nil] at h
  exact h

theorem permanent (n : Nat) :
    (turns (scan 0 (input ps)) (5+n)).ones.length=20*bad ps := by
  let m := 20*bad ps
  have f (k : Nat) :
      turns ⟨0,many 2 m⟩ k=⟨0,many 2 m⟩ ∨ turns ⟨0,many 2 m⟩ k=⟨0,many 1 m⟩ := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [turns]
      rcases ih with u|u
      · rw [u];exact Or.inr (runOn m).2.run
      rw [u];exact Or.inl (runOn m).1.run
  rw [ForwardLoom.Bobbin.Fifo.turns.add,(generations ps).2.2]
  rcases f n with h|h <;> rw [h] <;> exact List.length_replicate

theorem halts : Stops ps ↔ same ps=true := by
  change (∃t,line ForwardLoom.Bobbin.source (input ps) t=[]) ↔ _
  rw [ForwardLoom.Bobbin.Fifo.halt,ForwardLoom.Bobbin.Fifo.Depth.drop _ 5,
    (measure ps).2]
  constructor
  · rintro ⟨n,h⟩
    have g := permanent ps n
    rw [ForwardLoom.Bobbin.Fifo.turns.add,h,List.length_nil] at g
    omega
  intro h
  rw [(generations ps).2.2,h,Nat.mul_zero]
  exact ⟨0,rfl⟩

theorem equal {u v : Word} (h : u.length=v.length) : Stops (u.zip v) ↔ u=v := by
  rw [halts,Compare.equal h]

end Rule30.QueueVeto.Clash
