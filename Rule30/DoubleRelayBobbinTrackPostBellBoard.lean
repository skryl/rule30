import Rule30.DoubleRelayBobbinTrackPostBellReport

/-! A finite installation whose sensor phase is independent of the
actual movement of the selected tap, including its unknown depth. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open Resume (Board Record tick pin bit permit)
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H) (a : Board P w) (i : Nat)

def output : Row :=
  let d := order a.clock P w i
  Mask.row a.x d.date d.hops (permit a.clock P w i)

include h

theorem cut :
    let d := order a.clock P w i
    Post.start d.date d.hops=a.clock.tap (3*i+1) := by
  intro d
  change d.site-↑d.date=_
  rw [shifted h _ i rfl,Int.add_sub_cancel]

theorem preserve (j : Int) (l : a.clock.tap (3*i+1)≤j) : output a i j=a.x j := by
  dsimp only [output]
  rw [Mask.row,cut h a i,if_neg (by omega)]

theorem positive : 0<(order a.clock P w i).hops :=
  Nat.lt_of_lt_of_le (a.positive i 0 h) (Nat.le_add_right ..)

theorem pulsing :
    TrackChime.Cycle.Active (run (output a i) (order a.clock P w i).landing) 17036 := by
  rw [Record.landing,Record.receipt,Nat.add_assoc,run_add]
  exact Mask.station (Mask.ready a.x _ _ _) (positive h a i)

theorem closed : finite (output a i) ((order a.clock P w i).landing+17036) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j l
  rw [Int.ofNat_zero,Int.sub_zero,run_add]
  exact (pulsing h a i).west j l

def install : Board P w where
  x := output a i
  E := (order a.clock P w i).landing
  R := 17036
  pulse := pulsing h a i
  short := Nat.le_trans (by decide) (TrackChime.Cycle.large ..)
  data := fun j l => (preserve h a i j (by
    have z := Resume.depth a.clock (3*i+1)
    rw [show a.clock.d=38 from rfl] at z
    omega)).trans (a.data j l)

theorem exactAt (n : Nat) (e : a.E≤rank n) (r : a.R=17036)
    (l : P.length≤rank n) (b : w.length≤rank n) :
    Report (order a.clock P w (rank n)) (output a (rank n)) n
      (Resume.prior P w (rank n)) (stream P w (rank n)) := by
  let j := rank n
  let d := order a.clock P w j
  let u := permit a.clock P w j
  have v : run a.x d.date (here d.hops)=stream P w j := value h a.clock j rfl rfl
  have f : 0<d.hops := positive h a j
  have g := Mask.ready a.x d.date d.hops u
  have q := Mask.toggle a.x d.date d.hops u
  have z := Mask.invert a.x d.date d.hops u
  rw [v] at g q z
  have p : d.landing%85180=482 := phaseLock h j a
  have y : d.landing≤bound (rank n) := cost h j a e r l b
  rw [←a.enabled (rank n) h]
  refine ⟨(Mask.raw a.x d.date d.hops u).trans v,Mask.flag a.x d.date d.hops u,p,y,?_,?_,?_,?_⟩
  · rw [Record.receipt,run_add]
    exact Mask.crossed g f
  · intro m _
    obtain ⟨k,t⟩ := time y p m
    have a : probe n m=d.date+(64360*d.hops+482+85180*k) := by
      unfold Record.landing Record.receipt at t;omega
    rw [a,run_add]
    exact report g f k
  · intro m _
    obtain ⟨k,t⟩ := time y p m
    have c : probe n m-d.date=64360*d.hops+482+85180*k := by
      unfold Record.landing Record.receipt at t;omega
    rw [show probe n m-(order a.clock P w (rank n)).date=_ from c]
    exact report q f k
  intro m _
  obtain ⟨k,t⟩ := time y p m
  have c : probe n m-d.date=64360*d.hops+482+85180*k := by
    unfold Record.landing Record.receipt at t;omega
  rw [show probe n m-(order a.clock P w (rank n)).date=_ from c]
  exact report z f k

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
