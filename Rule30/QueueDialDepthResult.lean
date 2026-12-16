import Rule30.QueueDialDepthCost

/-! A single finite initial patch, a real moving Bobbin execution and one stationary receiver. The same single-site diagnostic reverses the report and removes every later parse at its original command number. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000


def alarm (u : Word) := ∃t,Flare.Mill.double (trace (encode.row u) 2) t

theorem result (i j : Nat) :
    let u := joined i j
    (alarm u ↔ stop u) ∧
    (alarm u ↔ ∃s,emptyVisit u s ∧ (map u).visit s<report u) ∧
    ((∃t,double (diagnostic u) t) ↔ ¬alarm u) ∧
    (run (encode.row u) (enters u) (site u)=true ↔ alarm u) := by
  intro u
  obtain ⟨a,b,c⟩ := sense i j
  have p : alarm u ↔ stop u := by
    rw [alarm,installed]
    exact ⟨fun ⟨t,z⟩ => Classical.byContradiction (fun g => (c g).1.absent t z),
      fun h => ⟨_,(b h).1.first.1⟩⟩
  refine ⟨p,p.trans (observation i j).symm,?_,?_⟩
  · rw [p]
    exact ⟨fun ⟨t,z⟩ h => (b h).2.absent t z,fun h => ⟨_,(c h).2.first.1⟩⟩
  rw [installed,p]
  exact a

theorem removed (i j : Nat) :
    let u := joined i j
    let q := map u
    ∀k, opening u<k → live bob (loadXY u) k →
      ∀m v, ¬parse q.runner m (q.sample (enters u) (site u) k) k v=true := by
  intro u q k g l m v
  have p : enters u<q.visit (opening u+1) := (executed i j).2.2.2.1
  have h : enters u≤q.visit k := by
    rcases Nat.eq_or_lt_of_le g with e|e
    · rw [←e];exact Nat.le_of_lt p
    exact Nat.le_of_lt (Nat.lt_trans p (q.rising _ _ l e))
  have z : boundary u≤site u-↑(10:Nat)+↑(opening u+1) := (range i j).2
  have r : boundary u≤site u-↑(10:Nat)+↑k := by omega
  exact q.afterStage 10 (site u) k l h (range i j).1 r m v

theorem crossed (i j : Nat) :
    let u := joined i j
    let q := map u
    let k := opening u+1
    let x := q.sample (enters u) (site u) k
    enters u<q.visit k ∧ parse q.runner (raw bob).length (frame q.board (q.visit k))
      k (steps (loadXY u) k)=true ∧ (∀m v,¬parse q.runner m x k v=true) ∧
    Rightmost x (frame q.board (q.visit k)) (site u-↑(enters u)) := by
  intro u q k x
  obtain ⟨l,_,_,t,_⟩ := executed i j
  exact ⟨t,((q.parseAt k l).2 _ _).mpr ⟨rfl,rfl⟩,
    removed i j k (Nat.lt_succ_self _) l,q.changed _ _ _ (Nat.le_of_lt t)⟩

theorem uncommon (n : Nat) (step : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) : ¬∀i j,accept ((joined i j).foldl step q) ↔ alarm (joined i j) := by
  intro h
  refine ForwardLoom.Bobbin.Fifo.Depth.infinite n _
    (ForwardLoom.Bobbin.Fifo.Depth.separate step q accept
      ForwardLoom.Bobbin.Fifo.Depth.bitPrefix
      (fun j => Copper.Loom.gap++ForwardLoom.Bobbin.Fifo.Depth.bitSuffix j) ?_)
  intro i j
  exact (h i j).trans ((result i j).1.trans (Copper.Loom.separated i j))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
