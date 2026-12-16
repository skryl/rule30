import Rule30.QueueDialChoirSignal

/-! Within one block of 143 consecutive genuine matching launches, every Flare phase occurs exactly once on the shared head tap. -/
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


def lane (u : Pairs) (p : Int) :=
  ((118*(p-38-address u-40*↑(delay u)))%143).toNat
def moment (u : Pairs) (p : Int) := delay u+lane u p
def point (u : Pairs) (p : Int) := address u+↑(moment u p)
def changed (u : Pairs) (p : Int) := Flare.Copy.flip (run (row u) (moment u p)) (point u p)
def column (u : Pairs) (p : Int) :=
  splice (trace (row u) 2) (trace (changed u p) 2) (moment u p)

variable (u : Pairs) (p : Int)

theorem small : lane u p<143 := by unfold lane;omega

theorem phase : (38+point u p+39*↑(moment u p))%143=p%143 := by
  unfold point moment lane;omega

theorem unique (t : Nat) (l : t<143)
    (g : (38+address u+40*↑(delay u+t:Nat))%143=p%143) :
    t=lane u p := by
  unfold lane;omega

theorem start (h : sameBits u=true) :
    visit u (lane u p) (Weft.index u)=moment u p ∧
    (runner u (lane u p)).tap (Weft.rank u)+↑(visit u (lane u p) (Weft.index u))=point u p :=
  ⟨instant u h _,by rw [rank,instant u h];rfl⟩

private theorem west (t : Nat) (l : delay u≤t) (b : t≤launch u)
    (z : Int) (g : z<address u+↑t+50) :
    run (row u) t z=Flare.bit (38+z+39*↑t) := by
  have a := Lead.west (Lead.ready bob (bundle u) u (cycles u) 0)
  have w := distant u
  have f : z+↑(t-delay u:Nat)<place u-169-32*↑(Lead.cost u) := by
    unfold place anchor Lead.anchor ray launch opening Lead.cost at *
    omega
  have e : run (row u) t z=run (layout u).stage (t-delay u) z := by
    rw [installed,Seal.Layout.stage,←run_add]
    change _=run (layout u).board (delay u+(t-delay u)) z
    rw [Nat.add_sub_of_le l]
  rw [e]
  have r : run (layout u).stage (t-delay u) z=
      Flare.bit (18-71*5-71*↑(Lead.cost u)+(z-(place u-169-32*↑(Lead.cost u)))+
        39*↑(t-delay u:Nat)) := a.below _ _ f
  rw [r]
  exact Flare.same (by unfold delay at l;unfold delay place Lead.pin Lead.cost;omega)

theorem field : Base (run (row u) (moment u p)) (point u p+50) (p+50) := by
  intro z g
  have w := phase u p
  have a := small u p
  by_cases b : moment u p≤launch u
  · rw [west u _ (by unfold moment;omega) b _ g]
    exact Flare.same (by omega)
  have d := distant u
  have y := bare u
  have m : z+↑(moment u p-launch u:Nat)<anchor u := by
    unfold ray point moment launch opening Lead.cost at *
    omega
  rw [show moment u p=launch u+(moment u p-launch u) by omega,run_add,
      (flank u).below _ _ m]
  exact Flare.same (by omega)

theorem literal : run (row u) (moment u p) (point u p)=Flare.bit p := by
  rw [field u p _ (by omega)]
  exact Flare.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
