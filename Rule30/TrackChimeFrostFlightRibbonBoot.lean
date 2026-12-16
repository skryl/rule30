import Rule30.TrackChimeFrostFlightRibbonWing
import Rule30.TrackChimeFrostFlightRibbonDistinct

/-! The station epochs at ages 2, 16, 128, ... can be counted
up to the first change. This initializes the reader spacing
without supplying a length or scanning the queue. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def Spacing (B U : Nat) :=
  ∃j, U=unitAt j ∧ B≤2*unitAt j ∧ ∀i,i<j → 2*unitAt i<B

theorem epoch (w : Word) (i : Nat) :
    2*unitAt i<age w ↔ i<w.length := by
  constructor
  · intro h
    by_cases l : w.length≤i
    · have := Stencil.loaded w i l;omega
    omega
  intro h
  induction i generalizing w with
  | zero =>
    have := Point.score (show w≠[] by intro a;subst w;simp at h)
    rw [age,show unitAt 0=1 from rfl]
    omega
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons] at h
      have t := ih w (by omega)
      unfold age at *
      rw [stretched,Snap.pack]
      omega

theorem boot (w : Word) (B U : Nat) :
    Wake (row w) B ∧ Spacing B U ↔ B=age w ∧ U=8^w.length := by
  rw [awake]
  constructor
  · rintro ⟨rfl,j,rfl,h,y⟩
    have e : ¬j<w.length := fun a => Nat.not_lt_of_ge h ((epoch w j).mpr a)
    have d : ¬w.length<j := fun a => Nat.lt_irrefl _ ((epoch _ _).mp (y _ a))
    rw [show j=w.length by omega,unitAt,Nat.pow_mul]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,_,by rw [unitAt,Nat.pow_mul],by have := Stencil.loaded w w.length (by omega);omega,
    fun i h => (epoch _ _).mpr h⟩

def Pair (x : Row) (B i n k : Nat) :=
  let t := instant i n k
  let a := Stencil.receiver i t - 13
  (run x (B+t) a,run x (B+t) (a+1))

theorem west (i : Nat) : Stencil.offset i+1<15 := by
  have d := (Stencil.distanceBound i).1
  show 15-↑(singleton.distance (3*i+1))+1<(15:Int)
  omega

theorem reads (w : Word) (i n k : Nat) :
    Pair (row w) (age w) i n k=pairAt (seed w) i n k := by
  have g := west i
  have l := sampled w (instant i n k) _ g
  have z := sampled w (instant i n k) (Stencil.offset i) (by omega)
  rw [observed,show Stencil.offset i+1+↑(instant i n k)=
      Stencil.offset i+↑(instant i n k)+1 by omega] at l
  rw [observed] at z
  unfold Pair pairAt Stencil.receiver
  dsimp only
  rw [z,show Stencil.offset i+↑(instant i n k)-13+1=
    Stencil.offset i+↑(instant i n k)+1-13 by omega,l]

theorem firstRead (w : Word) :
    readPair (run (row w) (age w) (-1), run (row w) (age w) 0)=w.head? := by
  have a : Online.At w 0 w 0 := by simp [Online.At,Snap.beginTime,unitAt,age]
  have y := Stencil.pairLaw a 0
  rw [←reads,Pair] at y
  have t : instant 0 0 0=0 := by decide +kernel
  have d : Stencil.receiver 0 0-13= -1 := by decide +kernel
  simpa only [t,d,Nat.add_zero,show (-1:Int)+1=0 by omega] using y

end Rule30.TrackChime.Frost.Flight.Ribbon
