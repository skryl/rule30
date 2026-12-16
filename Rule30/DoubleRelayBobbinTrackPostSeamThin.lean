import Rule30.DoubleRelayBobbinTrackPostSeamPulse
import Rule30.DoubleRelayBobbinTrackPostPureBand

/-! A candidate matching the launch only on a much shorter western
interval. The gate and the tested digit may change independently.
The stationary observation is forced low once the interval reaches
one common period into the eventual western exterior. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open Resume (Record Board)
open TagRelay.Apex.Fixed (baseline)
open HiddenTile.Ivy.Fifo (Word)
set_option maxRecDepth 1750

def Body (d : Record) (x : Row) (m : Nat) :=
  ∀j : Int,-↑m≤j → j<0 → Pure.dock x d.date d.hops j=control 0 j

def Open (d : Record) (x : Row) :=
  let z := Pure.dock x d.date d.hops
  z 0=false ∧ z 1=true ∧ z 3=false

def depth (d : Record) (a q b p : Nat) := b+d.date+160+d.hops+a+p*q

variable {d : Record} {x : Row} {a q b p : Nat}

theorem extendBody (e : Exterior (control 0) a q) (f : Exterior x b p)
    (u : 0<p) (v : 0<q) (w : Body d x (depth d a q b p)) :
    Routing.Op.LeftEq (Pure.dock x d.date d.hops) (control 0) := by
  have c : Exterior (Pure.dock x d.date d.hops) (b+d.date+(160+d.hops)) p := by
    rw [Pure.dock,show (160:Int)+↑d.hops=↑(160+d.hops:Nat) by omega]
    exact rebase (forward f d.date) _
  have m := extend c e u v (-(b+d.date+160+d.hops+a:Int)-1)
    (by omega) (by omega) (fun j l r => w j (by unfold depth;omega) (by omega))
  intro i l
  by_cases g : -↑(depth d a q b p)≤i
  · exact w i g l
  exact m _ (by unfold depth at g;omega)

theorem muted (o : Open d x) (l : 0<d.hops)
    (w : Routing.Op.LeftEq (Pure.dock x d.date d.hops) (control 0)) :
    ∀t≤15337,run x (d.landing+t) (-884)=baseline t := by
  let z := Pure.dock x d.date d.hops
  have h : Mask.Pin z (control 0) (z 2) (z 4) := ⟨w,o.1,o.2.1,rfl,o.2.2,rfl⟩
  have q := (Pure.gated h).send d.hops l
  have a : trip 0 z d.hops=view (run x d.receipt) 160 := by
    funext j
    rw [trip,show period 0=64360 from rfl,Record.receipt]
    unfold z Pure.dock
    rw [HiddenTile.Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [a] at q
  intro t r
  rw [Record.landing,Nat.add_assoc,run_add]
  exact courierTone q t r

theorem noHigh (e : Exterior (control 0) a q) (f : Exterior x b p)
    (u : 0<p) (v : 0<q) (o : Open d x) (l : 0<d.hops)
    (w : Body d x (depth d a q b p)) : run x (alarm d) (-884)=false :=
  (muted o l (extendBody e f u v w) 14038 (by decide)).trans off

theorem opened (x : Row) (t k : Nat) (u : Bool) :
    let d : Record := ⟨0,t,k,0⟩
    Open d (Mask.row x t k u) := by
  have h := Mask.ready x t k u
  exact ⟨h.one,h.two,h.four⟩

theorem thin {m : Nat} (w : Placed d x) (l : m≤64361*d.hops) : Body d x m := by
  intro j p r
  have z := w j (by unfold seam;omega) r
  exact z.trans (steady _ _ (by unfold seam;omega) r)

theorem preservedOpen {y : Row} (w : Open d x) (e : ∀j≥d.west,x j=y j) : Open d y := by
  have h (j : Int) (l : 0≤j) :
      Pure.dock y d.date d.hops j=Pure.dock x d.date d.hops j :=
    (d.transfer e _ _ (within d j (by unfold seam;omega))).symm
  exact ⟨(h 0 (by decide)).trans w.1,(h 1 (by decide)).trans w.2.1,
    (h 3 (by decide)).trans w.2.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
