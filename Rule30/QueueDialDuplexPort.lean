import Rule30.QueueDialDuplexCalendar

/-! The early observation agrees through the active head tap and everywhere east, even after arbitrary further evolution. Only the negative branches use an early observation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 55000


variable {m : Nat} {a b : Bool} {w : Word}

def voltage (w : Word) := run (board w).seed (board w).ticks (board w).site
def launch (w : Word) := (board w).clock.row (actual w)
def ray (w : Word) := (board w).clock.tap (rank w+1)
def hold (w : Word) := (board w).clock.P*2^rank w

theorem atCommand (g : Good m a b w) : TrackSignal.Route P (board w).clock (rank w) (actual w) := by
  rw [TrackSignal.route (P:=P) (w:=w) (board w).loaded (show (board w).clock.E=age 0 (input w) from rfl)]
  exact ⟨fun i r => moving g i (by omega),rfl⟩

theorem reading (g : Good m a b w) :
    ∀j v,parse (board w).clock (raw (program P)).length (launch w) j v=true ↔
      rank w=j ∧ v=(atRank P w (rank w)).tape := by
  have z : live (program P) (input w) (rank w) := fun i r => moving g i (by omega)
  have y := Binary.reaches (c:=(board w).clock) rfl z
  exact Binary.parsed _ y.2.1 y.2.2

theorem action (g : Good m a b w) :
    ∃s,2^rank w≤s ∧ (∀d,Move (board w).clock (shape (program P)) (launch w) d ↔ d=s) ∧
      actual w+s=elapsed (program P) (input w) (rank w+1) := by
  obtain ⟨_,_,s,q,y,z,_⟩ := Binary.move (p:=program P) (board w).loaded rfl (moving g)
  obtain ⟨u,d⟩ := List.head?_eq_some_iff.mp (vote g)
  have l := Binary.reaches (c:=(board w).clock) rfl
    (show live (program P) (input w) (rank w) from fun i e => moving g i (by omega))
  have f := l.2.1
  have h := l.2.2
  change _=age (rank w) (atRank P w (rank w)).tape at f
  change (atRank P w (rank w)).tape.length≤_ at h
  rw [d] at f h
  have r := (Binary.rawMove _ (p:=program P) (board w).loaded f h s).mp ((y _).mpr rfl)
  exact ⟨s,by rw [r];exact TrackSignal.Beacon.early P _ _ _,y,z⟩

theorem shared (g : Good m a b w) (t : Nat) (i : Int) (l : ray w≤i) :
    frame (launch w) t i=frame ((board w).clock.row (board w).u) t i := by
  have r := (board w).clock.decrease (rank w+1)
  change (board w).clock.tap (rank w+2)<(board w).clock.tap (rank w+1) at r
  apply Ruler.same (a:=ray w) _ t _ l
  intro z b
  rw [launch,←offset g]
  exact (board w).clock.periodic _ _ _ _ (by unfold ray at b;omega)

private theorem witness (w : Word) : ∃v,(board w).epoch+(board w).u=age (board w).j v := by
  have g (x y : Bool) : ∃v,2051+2*x.toNat+2*y.toNat=2*Binary.body v+5 := by
    cases x <;> cases y
    · exact ⟨List.replicate 10 false,by decide⟩
    · exact ⟨ten,by decide⟩
    · exact ⟨ten,by decide⟩
    · exact ⟨false::true::List.replicate 8 false,by decide⟩
  obtain ⟨v,y⟩ := g (first w) (second w)
  exact ⟨v,by rw [scheduled,scale,y];rfl⟩

theorem ready (w : Word) : QueueVeto.FuseTrack.Ready (board w).seed (board w).ticks := by
  obtain ⟨v,d⟩ := witness w
  exact (board w).gap (by change 10≤rank w;unfold rank;omega) v d

theorem relay (g : Good m a b w) :
    frame (launch w) (hold w) (ray w)=voltage w :=
  (shared g _ _ (Int.le_refl _)).trans (board w).rawTap

private theorem real (c : QueueVeto.FuseTrack.Trial) (k : Nat) (v : Word)
    (q : c.epoch+k=age c.j v) :
    frame (c.clock.row k) (c.clock.P*2^c.j) (c.clock.tap (c.j+1))=v.headD true := by
  have z := c.rows (k+2^c.j) c.pin (Int.le_refl _)
  rw [←Nat.add_assoc,q,show c.pin+c.shift=TrackSignal.Span.ray c.P c.j by
    unfold QueueVeto.FuseTrack.Trial.shift;omega] at z
  rw [c.tap,←Clock.add]
  rw [Clock.add] at z
  exact z.trans (TrackSignal.Beacon.voltage c.P c.j v)

theorem sourceValue (g : Good m a b w) :
    frame (launch w) (hold w) (ray w)=(atRank P w (rank w)).tape.headD true :=
  real (board w) (actual w) _ (Binary.reaches (c:=(board w).clock) rfl
    (show live (program P) (input w) (rank w) from fun i r => moving g i (by omega))).2.1

theorem value (g : Good m a b w) : voltage w=(a^^b) := by
  rw [←relay g,sourceValue g]
  obtain ⟨v,h⟩ := List.head?_eq_some_iff.mp (vote g)
  rw [h];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
