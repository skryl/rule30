import Rule30.HiddenFollowTallyInput

/-!
One raw bit and an unbounded signed timing register on a single
ordinary orbit. The common terminal section converts every last
bit to the same pulse, preserving the entire signed total.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open Ruler (frame)
open Bridge (Arrival)

def init (a b c : Bool) := !((a || b) && c)
def time (d : Bool) (u : List Job) :=
  ((1909:Int)+9260*↑u.length-34*total d u).toNat
def site (d : Bool) (u : List Job) : Int := -2412-12354*↑u.length+↑(time d u)
def contact (d : Bool) (u : List Job) := time d u+3242

theorem clock (d : Bool) (u : List Job) :
    ↑(time d u)+34*total d u=(1909:Int)+9260*↑u.length ∧
    ↑(contact d u)+34*total d u=(5151:Int)+9260*↑u.length := by
  have e := bound d u
  unfold contact time
  omega

theorem trace (x : Row) (a b c : Bool) (u v : List Job) :
    let y := load x a b c (u++v)
    let d := init a b c
    let j := (-1737:Int)-12354*↑u.length
    ∃ s t, Arrival y j (3+90*u.length) s t ∧
      Placed y j (3+90*u.length) (program v) ∧
      Tap.value s=result d u ∧ t+mark s=time d u := by
  obtain ⟨h,r⟩ := loaded x a b c (u++v)
  rw [program,append,List.append_assoc] at r
  obtain ⟨s,t,h1,h2,h3,h4⟩ := execute (v:=v) r (Bridge.launch h)
  have e : ∀ z : Bool, Tap.value (Bridge.enter z)=(!z) ∧
      1409+12*z.toNat+mark (Bridge.enter z)=1909 := by decide
  rw [(e _).1] at h3
  rw [(e _).1,(e _).2] at h4
  refine ⟨s,t,h1,h2,h3,?_⟩
  have w := (clock (init a b c) u).1
  unfold init at w ⊢
  omega

theorem orbit (x : Row) (a b c : Bool) (u v : List Job) :
    let y := load x a b c (u++v)
    let d := init a b c
    run y 155 0=(a || b) ∧ run y 375 0=(run y 155 0 && c) ∧
    run y (time d u) (site d u)=result d u := by
  obtain ⟨s,t,r,h,e,g⟩ := trace x a b c u v
  obtain ⟨l,z⟩ := Loop.Refire.Station.station (Bridge.upper (loaded x a b c (u++v)).1)
  have q := observe h r
  rw [frame,e,g,
    show (-1737:Int)-12354*↑u.length-675= -2412-12354*↑u.length by omega] at q
  exact ⟨l,z,q⟩

theorem delivered (x : Row) (a b c : Bool) (u : List Job) :
    Arrival (load x a b c u) (ray u.length) (35+90*u.length) State.low
      (contact (init a b c) u) := by
  obtain ⟨s,t,r,h,_,g⟩ := trace x a b c u []
  have y := terminal h r
  rwa [List.append_nil,g,show (-1737:Int)-12354*↑u.length-4983=ray u.length by
    unfold ray;omega,show 3+90*u.length+32=35+90*u.length by omega] at y

end Rule30.HiddenFollow.Phase.Tally
