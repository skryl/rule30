import Rule30.QueueDialWeftGain

/-! Each branch has an exact alternative head with the same tail and authentic table. Both alternatives occur on the very same underlying orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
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
set_option maxHeartbeats 150000


variable (u : Pairs)

def alternate (u : Pairs) := (!sameBits u)::(tape u (index u)).tail
def normal (u : Pairs) := age (index u) (alternate u)-age 0 (Lace.Mark.input u)
def other (u : Pairs) := (layout u).runner.row (normal u)
def start (u : Pairs) := visit u (index u)
def atStart (u : Pairs) := frame (row u) (start u)

theorem motion (k : Nat) (l : live bob (Lace.Mark.input u) (k+1)) :
    (∀j v,parse (layout u).runner (raw bob).length (frame (row u) (visit u k)) j v=true ↔
      k=j ∧ v=tape u k) ∧
    ∃t,0<t ∧ (∀v,Move (layout u).runner (shape bob) (frame (row u) (visit u k)) v ↔ v=t) ∧
      visit u k+pace u*t=visit u (k+1) := by
  rw [installed]
  have h : live bob (Lace.Mark.input u) k := fun i g => l i (Nat.lt_succ_of_lt g)
  obtain ⟨t,p,r,e,_⟩ := (layout u).advance k l
  exact ⟨((layout u).parseAt k h).2,t,p,r,e⟩

private theorem both {c : Clock} {k m n : Nat} {b : Bool} {v : Word}
    (h : c.E+m=age k (b::v)) (g : c.E+n=age k ((!b)::v)) :
    Rightmost (c.row m) (c.row n) (c.tap (k+1)) := by
  cases b
  · have e := Binary.contrast c g h
    exact ⟨Ne.symm e.1,fun i l => (e.2 i l).symm⟩
  exact Binary.contrast c h g

theorem twin :
    let c := (layout u).runner
    parse c (raw bob).length (other u) (index u) (alternate u)=true ∧
    (∀t,Move c (shape bob) (other u) t ↔
      t=Binary.cost bob (index u) (!sameBits u) (tape u (index u)).tail) ∧
    Rightmost (atStart u) (other u) (tap u) := by
  intro c
  have l : live bob (Lace.Mark.input u) (index u+1) := Lace.Mark.active u
  have h : live bob (Lace.Mark.input u) (index u) :=
    fun i e => l i (Nat.lt_succ_of_lt e)
  obtain ⟨_,a,b⟩ := Binary.reaches (c:=c) rfl h
  change c.E+_=age (index u) (tape u (index u)) at a
  change (tape u (index u)).length≤Binary.capacity c (raw bob).length (index u) at b
  rw [(typeAt u).1] at a b
  have e : c.E+normal u=age (index u) (alternate u) := by
    have t : 2^index u≤age (index u) (alternate u) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have f := startBound u
    have ca : c.E=age 0 (Lace.Mark.input u) := by
      change (layout u).runner.E=_
      rw [Seal.Layout.calibration,Seal.Layout.input];rfl
    rw [ca]
    unfold normal;omega
  refine ⟨(Binary.parsed c e b ..).mpr ⟨rfl,rfl⟩,
    Binary.rawMove c (layout u).loaded e b,?_⟩
  rw [atStart,installed,start,visit,←(layout u).active]
  exact both a e

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
