import Rule30.QueueDialQuotaResult

/-! A dyadic slowdown and an arbitrary extra period delay preserve literal headers, advancing the tap rank by the slowdown exponent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


variable (c : Clock) (b s : Nat)
def scaled (e : Nat) (d : Int) (g : c.d≤d) : Clock where
  x := frame c.x s
  d := d
  P := 143*c.P*2^b
  E := e
  B j := (d-c.tap (b+j)).toNat
  H i h := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add,Nat.mul_comm 143,Nat.mul_assoc]
    exact Ruler.same (c.fixed _) s i (by omega)
  L j := by
    rw [show d-↑(d-c.tap (b+j)).toNat=c.tap (b+j) by unfold Clock.tap;omega,
      Nat.mul_assoc,←Nat.pow_add]
    exact (Choir.front c s (b+j)).1

theorem shared (e : Nat) (d : Int) (g : c.d≤d) (j : Nat) :
    (scaled c b s e d g).tap j=c.tap (b+j) := by
  apply ((scaled c b s e d g).change j).unique
  change Rightmost (frame (frame c.x s) (143*c.P*2^b*2^j)) _ _
  rw [Nat.mul_assoc,←Nat.pow_add]
  exact Choir.front c s (b+j)

variable (q : Seal.Layout) (w : Word) (t r : Nat)

def speed := 143*q.runner.P*2^b
def beginAt := t+speed b q*(r+age 0 w)
def reader := scaled q.runner b (beginAt b q w t r) (age 0 w)
  (Choir.here q w t) (Choir.east q w t)
def visit (j : Nat) := t+speed b q*(r+age j (tapeAt q.p w j))

theorem tap (j : Nat) : (reader b q w t r).tap j=q.runner.tap (b+j) := shared _ _ _ _ _ _ _

theorem physical {n : Nat} (h : q.w=Choir.pack (raw q.p++w) n) (l : t<n)
    (j : Nat) (g : j<(raw q.p++w).length) :
    frame q.board t (Choir.here q w t+↑j)=(raw q.p++w)[j] ∧
    (reader b q w t r).x (Choir.here q w t+↑j)=(raw q.p++w)[j] := by
  have z := (Choir.physical q w t h l j g).1
  have a := Choir.east q w t
  refine ⟨z,?_⟩
  change frame q.runner.x (beginAt b q w t r) _=_
  rw [beginAt,speed,Nat.add_comm, Ruler.add, Nat.mul_comm 143,Nat.mul_assoc,Nat.mul_assoc]
  exact (Ruler.same (q.runner.fixed _) t _ (by omega)).trans z

theorem loaded {n : Nat} (h : q.w=Choir.pack (raw q.p++w) n) (l : t<n) :
    Binary.Loaded (reader b q w t r) q.p := by
  rw [Binary.Loaded,Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ g
  rw [List.getElem_ofFn]
  change (reader b q w t r).x (Choir.here q w t+↑i)=_
  rw [(physical b q w t r h l i (by rw [List.length_append];omega)).2,List.getElem_append_left g]

theorem active (j : Nat) (a : live q.p w j) :
    (reader b q w t r).row (elapsed q.p w j)=frame q.board (visit b q w t r j) := by
  have g : age 0 w+elapsed q.p w j=age j (tapeAt q.p w j) :=
    (Binary.reaches (c:=reader b q w t r) rfl a).2.1
  change frame (frame q.board (beginAt b q w t r)) (speed b q*elapsed q.p w j)=_
  rw [←Ruler.add,beginAt,visit,←g,←Nat.add_assoc r,Nat.add_assoc,←Nat.mul_add]

theorem parsed (j : Nat) (a : live q.p w j) :
    ∀k v,parse (reader b q w t r) (raw q.p).length (frame q.board (visit b q w t r j)) k v=true ↔
      j=k ∧ v=tapeAt q.p w j := by
  obtain ⟨_,e,d⟩ := Binary.reaches (c:=reader b q w t r) rfl a
  rw [←active _ _ _ _ _ j a]
  exact Binary.parsed _ e d

theorem advance {n : Nat} (h : q.w=Choir.pack (raw q.p++w) n) (l : t<n)
    (j : Nat) (a : live q.p w (j+1)) :
    ∃s,0<s ∧ (∀d,Move (reader b q w t r) (shape q.p) (frame q.board (visit b q w t r j)) d ↔ d=s) ∧
      visit b q w t r j+speed b q*s=visit b q w t r (j+1) := by
  have e : live q.p w j := fun i g => a i (Nat.lt_succ_of_lt g)
  obtain ⟨_,_,s,v,c',d,_⟩ := Binary.move (loaded _ _ _ _ _ h l) rfl a
  rw [active _ _ _ _ _ _ e] at c'
  refine ⟨s,v,c',?_⟩
  have u : age 0 w+elapsed q.p w (j+1)=age (j+1) (tapeAt q.p w (j+1)) :=
    (Binary.reaches (c:=reader b q w t r) rfl a).2.1
  have f : age 0 w+elapsed q.p w j=age j (tapeAt q.p w j) :=
    (Binary.reaches (c:=reader b q w t r) rfl e).2.1
  rw [visit,visit,←u,←f,←d,Nat.add_assoc,←Nat.mul_add,Nat.add_assoc,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
