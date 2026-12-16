import Rule30.DoubleRelayBobbinTrackPostRecord

/-! The permit is computed from two earlier moving reads. The
third input is admitted directly from the running source. The
closed receiver supplies the next moving-clock certificate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

def prior (P w : Word) (i : Nat) := stream P w (i-20) && stream P w (i-10)
def permit (c : Clock) (P w : Word) (i : Nat) :=
  bit c P w (i-20) && bit c P w (i-10)

namespace Board
variable {P w : Word} {H : Prop} (a : Board P w) (i n : Nat)

def order : Record := ⟨i,tick a.clock P w i,(pin a.clock P w i-164).toNat,n⟩
def output := Mask.row a.x (a.order i 0).date (a.order i 0).hops (permit a.clock P w i)

variable (h : Latch.Emitter P w H)
include h

theorem valid : (a.order i n).valid a.clock P w := by
  have u : 164≤pin a.clock P w i := roomy a.clock h rfl i
  refine ⟨rfl,?_⟩
  rw [Record.site,Post.here,order]
  dsimp
  omega

theorem positive : 0<(a.order i n).hops := by
  have l := (interval a.clock h i).1
  have u := size a.clock i
  have f := gap_le a.clock i
  unfold gap at f
  have d : a.clock.d=38 := rfl
  change 0<(pin a.clock P w i-164).toNat
  rw [pin,Clock.tap];omega

theorem cut :
    start (a.order i n).date (a.order i n).hops=a.clock.tap (3*i+1) := by
  change (a.order i n).site-↑(a.order i n).date=_
  rw [←(a.valid i n h).2,←(a.valid i n h).1,pin,Int.add_sub_cancel]
  rfl

theorem preserve (j : Int) (l : a.clock.tap (3*i+1)≤j) : a.output i j=a.x j := by
  rw [output,Mask.row,a.cut i 0 h,if_neg (by omega)]

theorem raw : run a.x (a.order i n).date (a.order i n).site=stream P w i := by
  rw [←(a.valid i n h).2,←(a.valid i n h).1]
  exact read a.clock h i

theorem enabled : permit a.clock P w i=prior P w i := by
  rw [permit,read a.clock h,read a.clock h,prior]

theorem heard : (a.order i n).seen (a.output i) (prior P w i) (stream P w i) := by
  let d := a.order i n
  let u := permit a.clock P w i
  have l := a.positive i n h
  have r := Mask.ready a.x d.date d.hops u
  have s := Mask.toggle a.x d.date d.hops u
  have q := Mask.invert a.x d.date d.hops u
  have e : run a.x d.date (here d.hops)=stream P w i := a.raw i n h
  rw [e] at r s q
  rw [←a.enabled i h]
  refine ⟨(Mask.raw a.x d.date d.hops u).trans e,Mask.flag a.x d.date d.hops u,?_,
    ⟨Mask.crossed s l,fun j _=>Mask.reported s l j⟩,
    ⟨Mask.crossed q l,fun j _=>Mask.reported q l j⟩⟩
  constructor
  · rw [Record.receipt,run_add]
    exact Mask.crossed r l
  intro j _
  rw [Record.receipt,Nat.add_assoc,Nat.add_assoc,Fast.marker,TagRelay.Apex.Beacon.shift,←Nat.add_assoc _ 482 j]
  exact Mask.reported r l j

theorem pulsing : TrackChime.Cycle.Active (run (a.output i) (a.order i n).landing) 17036 := by
  rw [Record.landing,Record.receipt,Nat.add_assoc,run_add]
  exact Mask.station (Mask.ready a.x _ _ _) (a.positive i n h)

theorem closed : finite (a.output i) ((a.order i n).landing+17036) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j l
  rw [Int.ofNat_zero,Int.sub_zero,run_add]
  exact (a.pulsing i n h).west j l

def install : Board P w where
  x := a.output i
  E := (a.order i 0).landing
  R := 17036
  pulse := a.pulsing i 0 h
  short := Nat.le_trans (by decide) (TrackChime.Cycle.large ..)
  data := fun j l => (a.preserve i h j (by
    have z := depth a.clock (3*i+1)
    rw [show a.clock.d=38 from rfl] at z
    omega)).trans (a.data j l)

theorem after : (a.order i n).valid (a.install i h).clock P w := by
  obtain ⟨f,g⟩ := same a.clock h (z:=(a.install i h).clock) rfl rfl i
    (fun j l => (a.preserve i h j l).symm)
  exact ⟨f.symm.trans (a.valid i n h).1,g.symm.trans (a.valid i n h).2⟩

theorem cost (s : a.E≤i) (r : a.R=17036) :
    (a.order i n).stop≤Cost.endAt P.length w.length i n := by
  have e := Cost.time h a i s r
  have d := depth a.clock (3*i+1)
  rw [show a.clock.d=38 from rfl] at d
  unfold Record.stop Record.landing Record.receipt Record.range order Cost.endAt pin
  dsimp only
  omega

end Board
end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
