import Rule30.TrackChimeFrostFlightRibbonReference

/-! Measurements and decisions use only the moving marker,
station count, the raw calibration cells and the two raw
command cells. No specimen evolution is used as a lookup table. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def Contact (x : Row) (e : Int) (B i n T : Nat) (a : Int) (s : Bool × Bool) :=
  ∃d h, Station x e i d h ∧ T=B+(n+h+4*unitAt i) ∧ a=e+↑T-↑d+1 ∧
    s=(run x T (a-1),run x T a)

def Call (x : Row) (e : Int) (B i n : Nat) (b : Bool) :=
  ∃T a s, Contact x e B i n T a s ∧ readPair s=some b

theorem address (w : Word) (i t : Nat) :
    edge w+↑(age w+t:Nat)-↑(depth i)+1=Stencil.receiver i t+1-13 := by
  have e : Stencil.offset i=15-↑(depth i) := rfl
  rw [edge,Stencil.receiver,e];omega

theorem contact (w : Word) (i n T : Nat) (a : Int) (s : Bool × Bool) :
    Contact (row w) (edge w) (age w) i n T a s ↔
    T=age w+instant i n 1 ∧ a=Stencil.receiver i (instant i n 1)+1-13 ∧
      s=pairAt (seed w) i n 1 := by
  have h (t : Nat) : Stencil.receiver i t+1-13-1=Stencil.receiver i t-13 := by omega
  have j (t : Nat) : Stencil.receiver i t+1-13=Stencil.receiver i t-13+1 := by omega
  rw [←reads,Pair,instant,Nat.mul_one]
  constructor
  · rintro ⟨d,g,y,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := (measure _ _ _ _).mp y
    rw [address,h,j];exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,⟨hit _ _,light _ _⟩,rfl,(address _ _ _).symm,?_⟩
  rw [h,j]

theorem call (w : Word) (i n : Nat) (b : Bool) :
    Call (row w) (edge w) (age w) i n b ↔ Point.look (seed w) 1 i n=some b := by
  constructor
  · rintro ⟨T,a,s,y,l⟩
    rw [(contact _ _ _ _ _ _).mp y |>.2.2] at l
    exact l
  intro z
  exact ⟨_,_,_,(contact _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,z⟩

theorem ordered (w : Word) {i n T : Nat} {a : Int} {s : Bool × Bool}
    (z : Contact (row w) (edge w) (age w) i n T a s) :
    2*unitAt i<3*unitAt i ∧ 3*unitAt i+Stencil.lead i<T ∧ age w<T := by
  have y := ((contact ..).mp z).1
  have p := Nat.two_pow_pos (3*i)
  rw [y,instant,unitAt,Nat.mul_one];omega

end Rule30.TrackChime.Frost.Flight.Ribbon
