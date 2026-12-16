import Rule30.DoubleRelayBobbinTrackQuietAnchorForkCable

/-! After an n-tick right-moving scan, launch the westward
copy train directly. The compiler sees only the strict prefix
of the upper boundary history before this launch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def budget (n d : Nat) := n+d+560
def due (n d : Nat) := n+waitFor (budget n d) d
def origin (n d : Nat) := Motion.width (cmd d)+Motion.distance (budget n d)-n
def source (n d : Nat) : Int := ↑(origin n d)+1
def west (n d x : Nat) := wire x n (compile (cmd d) (back (budget n d)))
def row (n d x : Nat) := FeedRail.shift (origin n d) (build (west n d x) x)
def extent (n d : Nat) := Ray.added n+(reach (cmd d)+
  (Motion.distance (budget n d)+Motion.spanFor (budget n d) []))

theorem large (n d : Nat) : origin n d+n=Motion.width (cmd d)+Motion.distance (budget n d) := by
  unfold origin Motion.distance budget countFor
  omega

theorem align (n d : Nat) : source n d+↑n=tip (budget n d) d := by
  rw [source,tip,←large];omega

theorem prior {n d x y : Nat} (e : ∀i<n,Ray.readout x i=Ray.readout y i) :
    west n d x=west n d y := Ray.common e _

theorem table {n d : Nat} (e : (n+d)%2=0) (x : Nat) : FeedRail.Ground (west n d x) (extent n d) := by
  have h := Motion.tail (Motion.final_ground (budget n d) []) (cmd d)
  rw [Motion.parity,(size _).2,show decide ((d+560)%2=1)=decide (n%2=1) by
    simp only [decide_eq_decide];omega] at h
  exact Ray.wall n h (by unfold Motion.distance countFor;omega) x

def code (ns ds xs : Code Nat) :=
  FeedRail.encoding (fun w => origin (ns w) (ds w)) (fun w => extent (ns w) (ds w))
    (fun w => west (ns w) (ds w) (xs w)) xs

theorem encoded (ns ds xs : Code Nat) (w : Word) (e : (ns w+ds w)%2=0) :
    (code ns ds xs).row w=row (ns w) (ds w) (xs w) := FeedRail.encoded _ _ _ _ _ (table e _)

theorem upper (n d x t i : Nat) :
    run (row n d x) t (source n d+↑i+↑t)=(walk x t).testBit i := by
  rw [row,FeedRail.moved,FeedRail.shift,source,
    show (↑(origin n d):Int)+1+↑i+↑t-↑(origin n d)=1+↑i+↑t by omega]
  exact Ray.above _ _ _ _

theorem launch (n d x : Nat) :
    run (row n d x) n=cable (budget n d) d (walk x n) := by
  rw [flat,←large,row,FeedRail.moved]
  funext i
  rw [FeedRail.shift,FeedRail.shift]
  have z := congrFun (Ray.across x n (compile (cmd d) (back (budget n d)))) (i-↑(origin n d+n:Nat))
  rw [Diagonal.Packets.Ground.right,
    show i-↑(origin n d+n:Nat)+↑n=i-↑(origin n d) by omega] at z
  exact z

theorem report (n d x : Nat) :
    Report (row n d x) (due n d) ((walk x n).testBit 0) := receive (launch n d x) (Nat.le_refl _)

theorem forward (n d x : Nat) :
    Watched.alarm.eventually (row n d x) ↔ (walk x n).testBit 0=true := by
  have e := report n d x
  cases t : (walk x n).testBit 0 <;> rw [t] at e
  · exact ⟨fun p => (e p).elim,fun p => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,e.1⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
