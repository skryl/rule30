import Rule30.QueueDialChoirPhase
import Rule30.WatchHeadCanalNeedleReject

/-! One authentic high command launch is a permanent veto point. Clearing just that bit erases every parse with a high head and keeps site two on its clock. -/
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


def trial (u : Pairs) (p : Int) (t : Nat) := run (changed u p) (t-moment u p)
def altered (u : Pairs) (p : Int) (t : Nat) : Row :=
  fun j => trial u p t (j+↑t)

variable (u : Pairs) (p : Int)

theorem pointBound : 65<point u p := by
  have a := (enough u).2.2.2
  unfold point moment;omega

theorem early (t : Nat) (l : t<moment u p) :
    trace (row u) 2 t=Flare.Mill.Socket.clock t := by
  cases h : sameBits u
  · exact ((route u).2 h).1 _
  apply ((route u).1 h).1.1
  have := small u p
  unfold moment at l
  unfold due opening Lead.due;omega

theorem veto : run (row u) (moment u 34) (point u 34)=true ∧ Quiet (column u 34) := by
  refine ⟨by rw [literal];decide,?_⟩
  intro t
  rw [column,splice]
  split
  · exact early u 34 _ (by omega)
  have z := pointBound u 34
  have w : Base (run (row u) (moment u 34)) (point u 34+7) 41 := by
    intro i g
    rw [field u 34 _ (by omega)]
    exact Flare.same (by omega)
  rw [trace,changed,Tide.change w (by omega),Flare.Mill.Socket.clock]
  have := phase u 34
  exact Flare.same (by omega)

theorem frontAt (t : Nat) (l : moment u p≤t) :
    Rightmost (altered u p t) (frame (row u) t) (address u) := by
  have h : Rightmost (changed u p) (run (row u) (moment u p)) (point u p) := by
    refine ⟨by simp [changed,Flare.Copy.flip],?_⟩
    intro i a
    rw [changed,Flare.Copy.flip,if_neg (by omega)]
  have z := h.after (t-moment u p)
  rw [←run_add,Nat.add_sub_of_le l,show point u p+↑(t-moment u p:Nat)=address u+↑t by unfold point;omega] at z
  exact ⟨z.1,fun i g => z.2 _ (by omega)⟩

theorem erased (h : sameBits u=true) (m j : Nat) (v : Word) :
    ¬parse (runner u (lane u p)) m (altered u p (moment u p)) j (true::v)=true := by
  let t := lane u p
  have l : live bob (Lace.Mark.input u) (Weft.index u+1) := Lace.Mark.active u
  have e : live bob (Lace.Mark.input u) (Weft.index u) := fun i g => l i (Nat.lt_succ_of_lt g)
  have a := (Binary.reaches (c:=runner u t) rfl e).2.1
  obtain ⟨w,r⟩ := Lace.Mark.head u
  change _=age (Weft.index u) (Weft.tape u (Weft.index u)) at a
  change Weft.tape u (Weft.index u)=sameBits u::w at r
  rw [r,h] at a
  apply Binary.noHead a
  rw [view u t _ e,instant u h t]
  have z : (runner u t).tap (Weft.index u+1)=address u := rank u t
  rw [z]
  exact frontAt u p _ (Nat.le_refl _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
