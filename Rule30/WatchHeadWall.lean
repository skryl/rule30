import Rule30.WatchHeadTerminal

/-!
One period-155 background supports finite trains of either family,
regardless of the gate list or the lengths of the blank channels.
The terminal head sends the last value to an arbitrary accumulator
program with an exact first alarm time or permanent silence.
-/
namespace Rule30.Watched.Control.Motion.Head

open FeedRail Store Vault Vault.Ray
open Twelve.Guard (deadline)

def cost (m : Block) := m.span+186*(m.steps/2)

theorem scan_wall {m : Program} {n x : Nat} (p : n≤width m)
    (l : width m≤n+n+time m) (e : n%2=0) (v : time m%2=0) :
    (Block.scan x n m p l).Margin (cost (Block.scan x n m p l)) := by
  intro r a g f
  have t := Motion.fixed g m v
  have u : Tail (compile m r) (width m+186*(time m/2)+a) (decide (n%2=1)) := by
    rw [e];exact t
  have j := Ray.wall _ u (by omega) x
  dsimp only [cost,Block.scan]
  rw [show width m-n+186*((n+time m)/2)+a=added n+(width m+186*(time m/2)+a) by
    unfold added;omega]
  exact j

namespace Hidden

theorem shield (f : Gate) : (block f).Margin (cost (block f)) := by
  apply scan_wall _ _ (by decide)
  have k := (Duet.lengths [gate f]).2.2.2
  rw [(size f).2]
  omega

def endTrain : Terminal sensor where
  margin f := cost (block f)
  wall f := shield f
  final := finalHead 34 (by decide)
  size := finalMargin 34
  period := final_wall _ (by decide)
  read := by
    intro x b h
    obtain ⟨_,_,a,e⟩ := known h
    have t := final_ok (by decide : 34≤229) a
    have k : (walk x 34).testBit 0=b := congrArg Prod.fst e
    rw [k] at t
    exact t

theorem schedule {x : Nat} {b : Bool} (h : Live x b)
    (fs : List Gate) (ops : List Instruction) :
    let m := endTrain.block fs
    match verdict ops (Head.compute fs b) with
    | none => ¬alarm.eventually (m.initial x ops)
    | some i => First (m.initial x ops) (deadline m.steps+(100*i+1)) := by
  have t := Terminal.schedule (t:=endTrain) (b:=b) (x:=x) h fs ops
  rw [show fs.map sensor.meaning=fs from List.map_id _] at t
  exact t

end Hidden

namespace Gap

theorem guarded (n : Nat) (b : Bool) (odd : n%2=1) :
    (head n b).Margin (cost (head n b)) := by
  intro p a g f
  have v : Tail p a false := g
  have u : Tail (shove p true) (155+a) (decide (n%2=1)) := by
    rw [odd]
    exact v.shove true
  have c : Tail (wire 0 n (shove p true)) (added n+(155+a)) false :=
    Ray.wall n u (by omega) _
  dsimp only [cost,head,controller]
  rw [show n+1+186*((n+1)/2)+a=1+(2*n+(added n+(155+a))) by unfold added;omega]
  exact (c.insert _ _).insert _ _

theorem reloaded : charge.Margin (cost charge) := by
  intro p a g f
  have t := Motion.fixed g code (by rw [size.2])
  rw [size.1,size.2] at t
  exact t

theorem shield (c : Command) : c.block.Margin (cost c.block) := by
  have e : cost c.block=cost (head c.gap c.bit)+cost charge := by
    dsimp only [cost,Command.block,Command.gap,Block.next,head,charge]
    omega
  rw [e]
  intro p a g f
  exact Block.Margin.next (guarded _ _ (by unfold Command.gap;omega)) reloaded g f

def endTrain : Terminal drive where
  margin c := cost c.block
  wall c := shield c
  final := finalHead 0 (by decide)
  size := finalMargin 0
  period := final_wall _ (by decide)
  read := by
    intro x b h
    change x.testBit 0=b at h
    subst b
    exact final_ok (by decide : 0≤229) (by intro i hi;omega)

theorem schedule (x : Nat) (cs : List Command) (ops : List Instruction) :
    let m := endTrain.block cs
    match verdict ops (Head.compute (cs.map Command.eval) (x.testBit 0)) with
    | none => ¬alarm.eventually (m.initial x ops)
    | some i => First (m.initial x ops) (deadline m.steps+(100*i+1)) :=
  Terminal.schedule (t:=endTrain) (x:=x) (b:=x.testBit 0) rfl cs ops

end Gap
end Rule30.Watched.Control.Motion.Head
