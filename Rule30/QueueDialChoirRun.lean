import Rule30.QueueDialChoirCalendar

/-! All 143 phase offsets realize genuine complete Bobbin executions on this one unmodified orbit. They share a tap in moving coordinates. -/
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


variable (u : Pairs) (t : Nat)

theorem ready (l : t<143) : Binary.Loaded (runner u t) bob :=
  loaded (layout u) (Lace.Mark.input u) _ rfl l

theorem rank : (runner u t).tap (Weft.rank u)=address u := tap _ _ _ _

theorem view (j : Nat) (a : live bob (Lace.Mark.input u) j) :
    (runner u t).row (elapsed bob (Lace.Mark.input u) j)=frame (row u) (visit u t j) := by
  rw [installed]
  exact active (layout u) (Lace.Mark.input u) t j a

theorem header (l : t<143) (j : Nat) (g : j<(raw bob++Lace.Mark.input u).length) :
    let r := (runner u t).d+↑j
    frame (row u) t r=(raw bob++Lace.Mark.input u)[j] ∧
    frame (row u) (visit u t 0) r=(raw bob++Lace.Mark.input u)[j] := by
  intro r
  have z := view u t 0 (fun i e => False.elim (by omega))
  have y : elapsed bob (Lace.Mark.input u) 0=0 := Nat.sub_self _
  rw [y,Clock.zero] at z
  rw [←z,installed]
  exact physical (layout u) (Lace.Mark.input u) _ rfl l j g

theorem reading (j : Nat) (a : live bob (Lace.Mark.input u) j) :
    ∀k v,parse (runner u t) (raw bob).length (frame (row u) (visit u t j)) k v=true ↔
      j=k ∧ v=Weft.tape u j := by
  rw [installed]
  exact parsed (layout u) (Lace.Mark.input u) t j a

theorem motion (l : t<143) (j : Nat) (a : live bob (Lace.Mark.input u) (j+1)) :
    ∃s,0<s ∧ (∀d,Move (runner u t) (shape bob) (frame (row u) (visit u t j)) d ↔ d=s) ∧
      visit u t j+pace u*s=visit u t (j+1) := by
  rw [installed]
  exact advance (layout u) (Lace.Mark.input u) t (n:=143) rfl l j a

theorem writes (l : t<143) (h : sameBits u=true) :
    let j := Weft.index u
    let x := frame (row u) (delay u+t)
    ∃v,Weft.tape u j=true::v ∧ Weft.tape u (j+1)=v++[false] ∧
      parse (runner u t) (raw bob).length x j (true::v)=true ∧
      ∃s,0<s ∧ (∀d,Move (runner u t) (shape bob) x d ↔ d=s) ∧
        delay u+t+pace u*s=visit u t (j+1) := by
  intro j x
  obtain ⟨v,a,b⟩ := Lace.Mark.writing u
  rw [h] at a b
  have e : live bob (Lace.Mark.input u) (j+1) := Lace.Mark.active u
  have m := motion u t l j e
  have z := reading u t j (fun i f => e i (Nat.lt_succ_of_lt f))
  have d : visit u t j=delay u+t := instant u h t
  rw [d] at z m
  exact ⟨v,a,b,(z _ _).mpr ⟨rfl,a.symm⟩,m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
