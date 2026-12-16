import Rule30.QueueDialChoirClock

/-! Simultaneous physical clocks for a single literal queue. Each one parses its complete tape and enforces its own command timing. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


variable (q : Seal.Layout) (w : Word) (t : Nat)

def here := slot q (raw q.p++w) t
theorem east : q.runner.d≤here q w t := by
  change q.origin≤_
  unfold here slot;omega

def speed := 143*q.runner.P
def beginAt := t+speed q*age 0 w
def reader := pulse q.runner (beginAt q w t) (age 0 w) (here q w t) (east q w t)
def tick (j : Nat) := t+speed q*age j (Flare.Focus.Path.state q.p w j).tape
def rail (j : Nat) := frame q.board (tick q w t j)

theorem tap (j : Nat) : (reader q w t).tap j=q.runner.tap j :=
  shared _ _ _ _ _ _

theorem physical {n : Nat} (h : q.w=pack (raw q.p++w) n) (l : t<n)
    (j : Nat) (g : j<(raw q.p++w).length) :
    frame q.board t (here q w t+↑j)=(raw q.p++w)[j] ∧
    (reader q w t).x (here q w t+↑j)=(raw q.p++w)[j] := by
  have b := exposed _ q h t l j g
  have a := east q w t
  refine ⟨b,?_⟩
  rw [reader,beginAt,speed,display _ _ _ _ _ _ (by omega)]
  exact b

theorem loaded {n : Nat} (h : q.w=pack (raw q.p++w) n) (l : t<n) :
    Binary.Loaded (reader q w t) q.p := by
  rw [Binary.Loaded,Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ b
  rw [List.getElem_ofFn]
  change (reader q w t).x (here q w t+↑i)=_
  rw [(physical _ _ _ h l i (by rw [List.length_append];omega)).2,List.getElem_append_left b]

theorem active (j : Nat) (a : live q.p w j) :
    (reader q w t).row (elapsed q.p w j)=rail q w t j := by
  have g : age 0 w+elapsed q.p w j=age j (Flare.Focus.Path.state q.p w j).tape :=
    (Binary.reaches (c:=reader q w t) rfl a).2.1
  rw [reader,beginAt,speed,path,g]
  rfl

theorem parsed (j : Nat) (a : live q.p w j) :
    ∀k v,parse (reader q w t) (raw q.p).length (rail q w t j) k v=true ↔
      j=k ∧ v=(Flare.Focus.Path.state q.p w j).tape := by
  obtain ⟨_,b,d⟩ := Binary.reaches (c:=reader q w t) rfl a
  rw [←active _ _ _ j a]
  exact Binary.parsed _ b d

theorem advance {n : Nat} (h : q.w=pack (raw q.p++w) n) (l : t<n)
    (j : Nat) (a : live q.p w (j+1)) :
    ∃s,0<s ∧ (∀d,Move (reader q w t) (shape q.p) (rail q w t j) d ↔ d=s) ∧
      tick q w t j+speed q*s=tick q w t (j+1) := by
  have e : live q.p w j := fun i g => a i (Nat.lt_succ_of_lt g)
  obtain ⟨_,_,s,b,c,d,_⟩ := Binary.move (loaded _ _ _ h l) rfl a
  rw [active _ _ _ _ e] at c
  refine ⟨s,b,c,?_⟩
  have r := (Binary.reaches (c:=reader q w t) rfl a).2.1
  have f := (Binary.reaches (c:=reader q w t) rfl e).2.1
  rw [tick,tick,←r,←f,←d,Nat.add_assoc,←Nat.mul_add,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
