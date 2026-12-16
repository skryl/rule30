import Rule30.QueueDialChorusLine

/-! Keep all higher moving sites and all prior rank positions. Compare ordinary physical coordinates using a single translation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

namespace Line
variable (s : Line)

theorem western : Lower s.row 0 5 := by
  have z : s.wire.links-s.wire.contact=1 := by
    rw [Collision.Wire.links,show s.wire.extra=0 from rfl];omega
  rw [s.assembled (b:=s.beam 0) rfl]
  have h := s.wire.source (s.beam 0)
  rw [z] at h
  exact h

theorem west : Lower s.row (-328) 0 :=
  (Coupler.downstream s.western 8).phase (by decide)

theorem lower : Lower s.seed s.shift 5 := by
  intro i
  have h := s.western i
  rw [row,Copper.place,show s.shift+(0-↑i)=s.shift-↑i by omega] at h
  exact h

theorem before : s.shift<s.c.d := by
  have := s.inside;have := s.wire.positive;unfold shift;omega

def clock : Clock where
  x := s.seed
  d := s.c.d
  E := s.c.E
  P := s.c.P
  B j := Copper.locate s.seed s.c.d s.shift (s.c.P*2^j)
  H i h := by
    have u (j : Int) (l : s.c.d≤j) : s.seed j=s.c.x j :=
      s.equal _ (Int.lt_of_lt_of_le s.inside l)
    rw [Ruler.same u _ _ h,u _ h,s.c.H _ h]
  L j := Copper.found s.lower (Int.le_of_lt s.before) (s.period j)

theorem table {p : CTS.Program} (h : Binary.Loaded s.c p) :
    Binary.Loaded s.clock p := by
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact s.equal (s.c.d+↑i.val) (by have := s.inside;omega)

theorem taps (j : Nat) (l : j≤s.k+1) : s.clock.tap j=s.c.tap j := by
  have a : s.ray≤s.c.tap j := by
    rcases Nat.eq_or_lt_of_le l with e|k
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (s.c.decreasing k)
  apply (s.clock.change j).unique
  exact Copper.GuardMeet.transfer (s.c.change j) (fun i h => s.equal i (by omega))

theorem same (t : Nat) (i : Int) (h : s.ray<i) :
    frame s.seed t i=frame s.c.x t i := Ruler.same (fun _ l => s.equal _ (by omega)) _ _ (Int.le_refl _)

def point (t : Nat) (i : Int) := i+↑t-s.shift

theorem physical (t : Nat) (i : Int) :
    run s.row t (s.point t i)=frame s.seed t i := by
  rw [point,row,Copper.translate,show s.shift+(i+↑t-s.shift)=i+↑t by omega]
  rfl

theorem moving (t : Nat) (i : Int) :
    run s.row (s.c.P*t) (s.point (s.c.P*t) i)=s.clock.row t i := s.physical _ _

theorem aimed : s.point s.tick (s.clock.tap (s.k+1))=s.wire.tip := by
  have r : s.wire.home=s.wire.tip-↑s.tick := rfl
  rw [point,s.taps _ (Nat.le_refl _)]
  change s.ray+↑s.tick-s.shift=_
  unfold shift;omega

theorem genuine : s.clock.row s.elapsed (s.clock.tap (s.k+1))=s.beam 0 := by
  rw [s.taps _ (Nat.le_refl _)]
  change frame s.seed s.tick s.ray=_
  rw [s.surface _ (Int.le_refl _),Int.sub_self]

def edit (t : Nat) :=
  if t<s.tick then run s.row t else
    run (Copper.flip (run s.row s.tick) s.wire.tip) (t-s.tick)
def changed (i : Int) := s.edit s.tick (s.point s.tick i)

theorem excluded {v : Word} {b : Bool} (e : s.c.E+s.elapsed=age s.k (b::v))
    (m j : Nat) (w : Word) :
    ¬Binary.parse s.clock m s.changed j (b::w)=true := by
  apply Binary.noHead (c:=s.clock) (n:=s.elapsed) e
  have h : s.edit s.tick=Copper.flip (run s.row s.tick) s.wire.tip := by
    rw [edit,if_neg (by omega),Nat.sub_self,run]
  constructor
  · rw [changed,h,←s.moving]
    change Copper.flip _ _ _≠run s.row s.tick (s.point s.tick _)
    rw [s.aimed,Copper.flip,if_pos rfl];simp
  intro i l
  have z := s.aimed
  unfold point at z
  rw [changed,h,Copper.flip,if_neg (by unfold point;omega),←s.moving]
  rfl

theorem trial {b : Bool} (p : s.beam 0=b) : s.edit=s.wire.trial b := by
  funext t
  rw [edit,s.assembled p];rfl

end Line

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
