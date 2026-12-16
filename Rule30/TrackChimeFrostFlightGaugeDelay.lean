import Rule30.TrackChimeFrostFlightGaugeRecent

/-! Use a fixed number of whole profile returns for each symbol
and appendant. Both clocks are captured at arming time and
neither can recur before the pair has been read. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Ready (x : Row) (e : Int) (ds : List Nat) (s T : Nat) :=
  ∀r,s<r → r≤T → ¬Same x e ds s r

def Delay (x : Row) (e : Int) (q : List Nat) (s T : Nat) (b : Bool) (k t : Nat) :=
  ∃p r,Recent x e s p ∧ Ready x e p s T ∧ Ready x e q s T ∧
    Count x e p s (k*2) r ∧ Count x e q r (if b then 16 else 15) t

variable {w u : Word} {i n : Nat} {b : Bool}

theorem ready (w : Word) (r s L : Nat) (l : L<2^r) :
    Ready (Ribbon.row w) (Ribbon.edge w) (taps r) s (s+L) := by
  intro v p h
  exact ((returns w r s _).mpr rfl).2.2 v p (by omega)

theorem delay (g : Online.At w i (b::u) n) (k t : Nat) :
    Delay (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (Arm w i n) (Arm w i n+Stencil.lead i) b k t ↔
    t=Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) := by
  have h : Stencil.lead i<2^(3*i+1) := by
    rw [Nat.pow_succ];have z := (Stencil.limits i).2.2;unfold unitAt at z;omega
  have m := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (show 0<2 by decide)
    (show 3*i+1≤3*(i+u.length)+1+1 by omega))
  have e : Arm w i n+k*2*2^(3*(i+u.length)+1+1)+(if b then 16 else 15)*2^(3*i+1)=
      Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) := by
    rw [Arm,Arm,Point.direct,stretched,spacing,Nat.mul_assoc k 2,
      show 2^(3*i+1)=unitAt i*2 from Nat.pow_succ ..]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  constructor
  · rintro ⟨p,r,z,_,_,c,v⟩
    rw [(recent g _).mp z] at c
    rw [(counted ..).mp v,(counted ..).mp c,e]
  rintro rfl
  exact ⟨_,_,(recent g _).mpr rfl,ready _ _ _ _ m,ready _ _ _ _ h,
    (counted ..).mpr rfl,(counted ..).mpr e.symm⟩

def Dispatch (x : Row) (e : Int) (i s : Nat) (b : Bool) (k t : Nat) :=
  ∃q T a v, Read x e i s q T a v ∧ Stencil.readPair v=some b ∧ Delay x e q s T b k t

theorem dispatch (g : Online.At w i (b::u) n) (k t : Nat) :
    Dispatch (Ribbon.row w) (Ribbon.edge w) i (Arm w i n) b k t ↔
    t=Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) := by
  constructor
  · rintro ⟨q,T,a,v,l,_,z⟩
    rw [((sampled g ..).mp l).1,(date g l).1] at z
    exact (delay g ..).mp z
  intro y
  have l := (sampled g _ _ _ _).mpr ⟨rfl,(Ribbon.contact ..).mpr ⟨rfl,rfl,rfl⟩⟩
  refine ⟨_,_,_,_,l,(date g l).2,?_⟩
  rw [(date g l).1]
  exact (delay g ..).mpr y

end Rule30.TrackChime.Frost.Flight.Gauge
