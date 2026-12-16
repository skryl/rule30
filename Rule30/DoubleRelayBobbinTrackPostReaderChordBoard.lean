import Rule30.DoubleRelayBobbinTrackPostReaderChordCap

/-! One masked flight, with an always-open permit. Site 15 and both single-cell interventions are certified at the fixed Bell probes. The west is committed simultaneously for every eastern continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Chord
open Dovetail (Tile Service)
open Resume (Record)
variable {α : Type} (s : Service α) (a : α) (t : Tile) (n : Nat)
local notation "C" => t.clock s a
local notation "D" => t.order s a n
local notation "I" => Record.rank (t.order s a n)
local notation "W" => s.payload a
local notation "P" => s.period a
local notation "L" => exponent s.source (s.payload a)
local notation "J" => (3*Record.rank (t.order s a n)+1)
local notation "U" => Clock.distance (t.clock s a) (3*Record.rank (t.order s a n)+1)
local notation "B" => heads s.source (s.payload a) (Record.rank (t.order s a n))

local notation "Y" => order s a t n

def output := Mask.row (C).x (Y).date (Y).hops true
def update (m : Nat) : Tile := ⟨Bell.stop m,output s a t n⟩

theorem cut : Post.start (Y).date (Y).hops=(C).tap J := by
  change (Y).site-↑(Y).date=_
  rw [shifted,Int.add_sub_cancel]

theorem preserve (j : Int) (l : (C).tap J≤j) : output s a t n j=(C).x j := by
  rw [output,Mask.row,cut,if_neg (by omega)]

theorem report {m : Nat} (g : P=2^L) (l : threshold s.source I≤Bell.rank m) :
    Bell.Report Y (output s a t n) m true B := by
  let d := Y
  let x := (C).x
  have v : run x d.date (here d.hops)=B := value s a t n
  have f : 0<d.hops := positive s a t n
  have r := Mask.ready x d.date d.hops true
  have q := Mask.toggle x d.date d.hops true
  have z := Mask.invert x d.date d.hops true
  rw [v] at r q z
  have p : d.landing%85180=482 := phase s a t n g
  have y : d.landing≤Bell.bound (Bell.rank m) := cost s a t n g l
  refine ⟨(Mask.raw x d.date d.hops true).trans v,Mask.flag x d.date d.hops true,p,y,?_,?_,?_,?_⟩
  · rw [Record.receipt,run_add]
    exact Mask.crossed r f
  · intro j _
    obtain ⟨k,b⟩ := Bell.time y p j
    have e : Bell.probe m j=d.date+(64360*d.hops+482+85180*k) := by
      unfold Record.landing Record.receipt at b;omega
    rw [e,run_add]
    exact Bell.report r f k
  · intro j _
    obtain ⟨k,b⟩ := Bell.time y p j
    have e : Bell.probe m j-(Y).date=64360*d.hops+482+85180*k := by
      change Bell.probe m j-d.date=_
      unfold Record.landing Record.receipt at b;omega
    rw [e]
    exact Bell.report q f k
  intro j _
  obtain ⟨k,b⟩ := Bell.time y p j
  have e : Bell.probe m j-(Y).date=64360*d.hops+482+85180*k := by
    change Bell.probe m j-d.date=_
    unfold Record.landing Record.receipt at b;omega
  rw [e]
  exact Bell.report z f k

variable (m : Nat)
local notation "F" => update s a t n m

theorem image (j : Int) (l : Bell.west m≤j) :
    output s a t n j=(F).cord (s.east a) j := by
  by_cases r : 38≤j
  · have v := t.deep s a n
    rw [preserve s a t n j (by unfold Tile.limit Tile.edge at v;omega),(F).header _ _ r]
    exact t.header _ _ r
  have e : (F).edge<j := by
    change -885-(↑(Bell.stop m):Int)<j
    unfold Bell.west at l;omega
  exact ((F).inside _ _ e (by omega)).symm

theorem expands (g : P=2^L) (l : threshold s.source I≤Bell.rank m) :
    2*t.stop+1≤(F).stop ∧ (F).edge<t.limit ∧ Bell.west m≤(C).tap J := by
  have h := t.boundary s a n
  have z := Bell.after m m
  have c := cost s a t n g l
  have e := shifted s a t n
  have u : 164≤(Y).site := by unfold Record.site Post.here;omega
  have b := (Y).before
  have j : (F).stop=Bell.stop m := rfl
  unfold threshold at l
  unfold Tile.limit Tile.edge Bell.west
  rw [j]
  unfold Bell.stop
  unfold Bell.probe at z ⊢
  unfold Bell.bound at z c ⊢
  omega

theorem keep (g : P=2^L) (l : threshold s.source I≤Bell.rank m)
    (x : Row) (j : Int) (q : (C).tap J≤j) :
    t.cord x j=(F).cord x j := by
  by_cases u : 38≤j
  · rw [Tile.header _ _ _ u,Tile.header _ _ _ u]
  have k := (expands s a t n m g l).2.2
  exact (t.west (y:=s.east a) (by omega)).trans
    ((preserve s a t n j q).symm.trans ((image s a t n m j
      (Int.le_trans k q)).trans ((F).west (by omega))))

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
