import Rule30.TrackChimeFrostFlightPointLook

/-! A deletion-only survey uses one adjacent pair per
remaining symbol plus the empty pair. It is complete before
the first real write. All its samples are strictly ordered. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive Survey (x : Row) : Nat → Nat → Nat → Nat → Prop
  | terminal {i n} : look x 0 i n=none → Survey x i n i n
  | next {i n j t b} : look x 0 i n=some b →
      Survey x (i+1) (direct i n b) j t → Survey x i n j t

variable {w u : Word} {i n : Nat} {b : Bool}

theorem survey (g : Online.At w i u n) (j t : Nat) :
    Survey (seed w) i n j t ↔ j=i+u.length ∧ age w+t=unitAt j := by
  induction u generalizing i n with
  | nil =>
    have e : age w+n=unitAt i := by rw [g,Snap.beginTime,Snap.pack];simp
    have y := follows g 0
    rw [List.head?_nil] at y
    constructor
    · intro a
      cases a with
      | terminal => exact ⟨rfl,e⟩
      | next v => rw [y] at v;contradiction
    rintro ⟨rfl,a⟩
    rw [show t=n by omega]
    exact .terminal y
  | cons b u ih =>
    have y := follows g 0
    rw [List.head?_cons] at y
    have z := ih (bare g)
    rw [show i+1+u.length=i+(b::u).length by simp;omega] at z
    constructor
    · intro a
      cases a with
      | terminal v => rw [y] at v;contradiction
      | next v q =>
        rw [y] at v;cases v;exact z.mp q
    exact fun a => .next y (z.mpr a)

theorem range (i : Nat) (u : Word) :
    unitAt (i+u.length)=Online.period i u := by
  rw [Online.period,Drum.tail,unitAt,unitAt,Nat.mul_add,Nat.pow_add,
    Nat.mul_comm, Nat.pow_mul 2 3]

theorem available (g : Online.At w i u n) : ∃j t,Survey (seed w) i n j t := by
  have l := Nat.mul_le_mul_right (unitAt i)
    (show 1+Snap.pack u≤8^u.length by have := Snap.within u;omega)
  rw [←show age w+n=(1+Snap.pack u)*unitAt i from g] at l
  refine ⟨i+u.length,unitAt (i+u.length)-age w,(survey g _ _).mpr ⟨rfl,?_⟩⟩
  rw [range,Online.period,Drum.tail];omega

theorem before (i n : Nat) (b : Bool) :
    instant i n 0<instant (i+1) (direct i n b) 0 := by
  have := ready i n b
  unfold instant at *
  omega

theorem finish {j t : Nat} (g : Online.At w i (b::u) n)
    (s : Survey (seed w) (i+1) (direct i n b) j t) :
    unitAt j=Online.period i (b::u) ∧ instant j t 0<3*unitAt j := by
  obtain ⟨a,z⟩ := (survey (bare g) _ _).mp s
  have e := (Stencil.limits j).2.2
  rw [instant,Nat.mul_zero,Nat.add_zero]
  exact ⟨by rw [a,range,Online.tailStep i b u],by omega⟩

end Rule30.TrackChime.Frost.Flight.Point
