import Rule30.DoubleRelayBobbinTrackPostResume

/-! An external moving reader for any recovered clock. A tap may
start very far to the west. Extra full turns proportional to its
distance suffice to present its input east of the receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open TrackChime.Cycle (pause)
open TrackTriplet (stream rest init arm first moment)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false

variable (c : Clock) (P w : Word)

def extra (j : Nat) := 2^(j+2)*(35*c.distance (j+1))
def wait (j : Nat) := pause c j+extra c j

def due (i : Nat) (v : Hands) :=
  c.P*(first w+v.elapsed+skip (3*i) false+wait c (3*i))

def look (i : Nat) (v : Hands) :=
  let t := due c w i v
  run c.x t (c.tap (3*i+1)+↑t)

def schedule : Nat → Hands
  | 0 => ⟨0,3*(init w).length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance (Latch.table P) i v (look c w i v)

def tick (i : Nat) := due c w i (schedule c P w i)
def pin (i : Nat) := c.tap (3*i+1)+↑(tick c P w i)
def bit (i : Nat) := run c.x (tick c P w i) (pin c P w i)

theorem unmask (j : Nat) (u : Word) :
    c.row (launch j u+skip j false+wait c j) (c.tap (j+1))=u.headD false := by
  rw [wait,←Nat.add_assoc,extra,c.periodic _ (j+2) _ _ (c.decrease (j+1))]
  exact TrackChime.Cycle.unmask c j u

theorem phase (j : Nat) : wait c j%35=0 := by
  have g := TrackChime.Cycle.phase c j
  rw [wait,Nat.add_mod,g,extra,←Nat.mul_assoc,Nat.mul_right_comm,
    Nat.mul_mod_left]

variable {P w} {H : Prop} (h : Latch.Emitter P w H)
include h

theorem capture (i : Nat) : look c w i (arm P w i)=stream P w i := by
  have f : first w+(arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (Walker.follows (Latch.table P) (init w) i (h.ongoing i)).1
  rw [look,due,f]
  exact unmask c (3*i) (rest P w i)

theorem follows (i : Nat) : schedule c P w i=arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule,ih,capture _ h,←TrackTriplet.valid h]
    rfl

theorem read (i : Nat) : bit c P w i=stream P w i := by
  change look c w i (schedule c P w i)=_
  rw [follows c h,capture _ h]

theorem date (i : Nat) :
    tick c P w i=c.P*(first w+moment P w i+wait c (3*i)) := by
  rw [tick,follows _ h,due,moment,Nat.add_assoc (first w) (arm P w i).elapsed]

omit h

theorem depth (j : Nat) : c.tap j+↑j≤c.d := by
  induction j with
  | zero => rw [Clock.tap];omega
  | succ j ih =>
    have := c.decrease j
    omega

theorem preserve {z : Clock} (p : c.P=z.P) (j : Nat)
    (e : ∀i≥c.tap j,c.x i=z.x i) : c.tap j=z.tap j := by
  have a := c.change j
  have b := z.change j
  have f : ∀i≥c.tap j,c.row (2^j) i=z.row (2^j) i := by
    intro i l
    rw [Clock.row,Clock.row,p,Ruler.same e _ i l]
  rcases Int.lt_trichotomy (c.tap j) (z.tap j) with g|g|g
  · exact False.elim (b.1 ((f _ (by omega)).symm.trans ((a.2 _ g).trans (e _ (by omega)))))
  · exact g
  exact False.elim (a.1 ((f _ (by omega)).trans ((b.2 _ g).trans (e _ (by omega)).symm)))

include h in
theorem same {z : Clock} (p : c.P=z.P) (d : c.d=z.d) (i : Nat)
    (e : ∀j≥c.tap (3*i+1),c.x j=z.x j) :
    tick c P w i=tick z P w i ∧ pin c P w i=pin z P w i := by
  have a := preserve c p _ e
  have b : c.distance (3*i+1)=z.distance (3*i+1) := by
    unfold Clock.tap at a;omega
  have r : wait c (3*i)=wait z (3*i) := by
    rw [wait,wait,pause,pause,extra,extra,TrackChime.Cycle.count,TrackChime.Cycle.count,
      b,e _ (Int.le_refl _),a]
  have t : tick c P w i=tick z P w i := by rw [date _ h,date _ h,p,r]
  exact ⟨t,by rw [pin,pin,t,a]⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
