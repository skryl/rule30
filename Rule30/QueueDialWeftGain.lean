import Rule30.QueueDialWeftCross

/-! Every observed low is a physical gain point. One residue class gives two-way control within 77 cells of the true head. -/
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


variable (u : Pairs) (m : Nat)

theorem gain (l : 156≤m) (b : m≤gap u) (h : sameBits u=false) :
    Hit (column u m) (report u m) ∧ report u m≤due u+44 := by
  obtain ⟨_,w,d,_,_,_⟩ := Surge.response m l
  have y := placement u m l b
  have g := ((route u).2.2 h).1
  refine ⟨Surge.trigger (x:=run (row u) (contact u m)) ?_ w y.1 y.2.2.1 g y.2.2.2,
    by unfold report;omega⟩
  intro z k
  rw [contact,blocked u h _ _ (by omega)]
  exact Flare.same (by unfold contact at *;omega)

theorem loss (l : 156≤m) (b : m≤gap u) (r : m%78=44) (h : sameBits u=true) :
    Quiet (column u m) := by
  intro t
  rw [column,splice]
  split
  · rename_i e
    apply ((route u).2.1 h).1.1
    have y := (enough u).2.1
    have f := (large u).2.2
    have k := Surge.earlier m (by omega)
    unfold contact launch at e
    unfold due Lead.due station Lead.station delay at *
    omega
  have s := ((route u).2.1 h).2.2
  have v := Surge.localLoss s m l r (placement u m l b).1 (t-contact u m)
  have a : run (row u) (contact u m)=run (run (row u) (launch u)) (Surge.cross m) := by
    rw [contact,run_add]
  rw [trace,altered,a,cell,v,Flare.Mill.Socket.clock]
  have p := base u
  unfold contact at *
  exact Flare.same (by omega)

theorem switch (l : 156≤m) (b : m≤gap u) (r : m%78=44) :
    (Lace.Mark.Stops u → value u m=true ∧ Hit (trace (row u) 2) (due u) ∧ Quiet (column u m)) ∧
    (¬Lace.Mark.Stops u → value u m=false ∧ Quiet (trace (row u) 2) ∧ Hit (column u m) (due u)) := by
  rw [←equivalent,literal u m l]
  constructor
  · intro h
    exact ⟨h,((route u).2.1 h).1,loss u m l b r h⟩
  intro g
  have h : sameBits u=false := by simpa using g
  have a : report u m=due u := by
    rw [report,Surge.shift,r,show (Surge.sample 44).shift=0 by decide +kernel]
    simp
  exact ⟨h,((route u).2.2 h).1,a ▸ (gain u m l b h).1⟩

def close (u : Pairs) := gap u-(gap u-44)%78

theorem nearest : 305≤close u ∧ close u≤gap u ∧ gap u≤close u+77 ∧ close u%78=44 := by
  have h := (enough u).1
  unfold close;omega

theorem series (i : Nat) (a : i≤15*u.length+2) :
    156≤200+78*i ∧ 200+78*i≤gap u ∧ (200+78*i)%78=44 := by
  have h := (enough u).1
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
