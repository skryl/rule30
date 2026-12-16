import Rule30.TrackChimeFrostFlightParityLine

/-! An auxiliary no-append walk follows dividers west, from
one stationary site to the next. Its empty station returns the
second and third packet times to the writer. -/
namespace Rule30.TrackChime.Frost.Flight.Parity
open HiddenTile.Ivy.Fifo (Word)
open Online (At gapAt period)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive Walk (f : Stream) (hot : Bool) : Nat → Nat → Nat → Nat → Prop
  | endAt {i n} : head f hot i n=none → Walk f hot i n i n
  | next {i n j t b} : head f hot i n=some b →
      Walk f hot (i+1) (direct i n b) j t → Walk f hot i n j t

def ends (w : Word) (i : Nat) (u : Word) (j t : Nat) :=
  j=i+u.length ∧ age w+t=Online.period i u

variable {w u : Word} {n i : Nat} {b hot : Bool} {f : Stream}

theorem walk (h : Feed w f) (g : Online.At w i u n) (l : mode w i n hot) (j t : Nat) :
    Walk f hot i n j t ↔ ends w i u j t := by
  induction u generalizing i n with
  | nil =>
    have e : age w+n=Online.period i [] := by
      rw [g];simp [Online.period,Drum.tail,Snap.beginTime,Snap.pack]
    have y := correctHead h g l
    rw [List.head?_nil] at y
    constructor
    · intro a
      cases a with
      | endAt => exact ⟨rfl,e⟩
      | next v => rw [y] at v;contradiction
    rintro ⟨rfl,a⟩
    rw [show t=n by omega]
    exact .endAt y
  | cons b u ih =>
    have y := correctHead h g l
    rw [List.head?_cons] at y
    have z := ih (walkTime g) (keep l b)
    rw [ends,Online.tailStep i b u,show i+1+u.length=i+(b::u).length by
      simp;omega] at z
    constructor
    · intro a
      cases a with
      | endAt v => rw [y] at v;contradiction
      | next v q =>
        rw [y] at v
        cases v
        exact z.mp q
    exact fun a => .next y (z.mpr a)

theorem endPeriod (i : Nat) (u : Word) :
    unitAt (i+u.length)=Online.period i u := by
  induction u generalizing i with
  | nil => simp [Online.period,Drum.tail]
  | cons b u ih =>
    rw [show i+(b::u).length=i+1+u.length by simp;omega,ih,Online.tailStep i b u]

def returned (i j t : Nat) := 2*t+j+(j-i)

def Echo (f : Stream) (hot : Bool) (i x a c : Nat) :=
  ∃j t,Walk f hot (i+1) x j t ∧
    a=returned i j (t+unitAt j) ∧ c=returned i j (t+unitAt j+unitAt j)

theorem echo (h : Feed w f) (g : Online.At w i (b::u) n) (l : mode w i n hot)
    (a c : Nat) :
    Echo f hot i (direct i n b) a c ↔
    age w+age w+a=4*Online.period i (b::u)+i+2*(b::u).length ∧
    c=a+2*Online.period i (b::u) := by
  have q := periodSize g
  have z := walk h (walkTime g) (keep l b)
  have r := Online.tailStep i b u
  have j : i+1+u.length=i+(b::u).length := by simp;omega
  constructor
  · rintro ⟨m,t,v,rfl,rfl⟩
    obtain ⟨e,d⟩ := (z m t).mp v
    rw [r] at d
    rw [e,j,endPeriod]
    unfold returned
    omega
  rintro ⟨y,v⟩
  let s := Online.period i (b::u)-age w
  refine ⟨i+(b::u).length,s,(z _ _).mpr ⟨j.symm,?_⟩,?_⟩
  · rw [r]
    unfold s;omega
  rw [endPeriod]
  unfold returned s
  omega

end Rule30.TrackChime.Frost.Flight.Parity
