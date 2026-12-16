import Rule30.FlareTrackCoincideStrideBoard
import Rule30.DoubleRelayBobbinTrackStrideFold

/-! The same two physical rows supply a family of noise-filled inputs of arbitrary dyadic width. Initial widths remain visible only in the source addresses. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Strobe

variable {u : Word} {f : Nat → Option Nat}

theorem enlarge (h : 0<P.length) (a : Stride.Expansion w u r)
    (e : relay x d P u f) : relay x d P w f := by
  refine ⟨e.1,e.2.1,fun j o => ?_⟩
  have q := e.2.2 j o
  cases c : f j with
  | none => rw [c,frame] at q;exact q
  | some i =>
    rw [c,frame] at q
    have b := Stride.lifted h a i 0
    rw [Nat.add_zero,Nat.add_zero] at b
    rwa [frame,b,Stride.lifted h a i 10,Stride.lifted h a i 20]

end Strobe

namespace Trial

def padded (b : Bool) (r : Nat) (extra : Nat → Bool) : Word :=
  List.ofFn fun i : Fin (2^r*5) =>
    if i.val%2^r=0 then (input b)[i.val/2^r]?.getD false else extra i.val

theorem projection (b : Bool) (r : Nat) (extra : Nat → Bool) :
    Stride.Expansion (padded b r extra) (input b) r := by
  refine ⟨by rw [padded,List.length_ofFn];rfl,?_,by change 0<5;decide⟩
  intro i
  have z : 0<2^r := Nat.two_pow_pos _
  rw [padded]
  by_cases q : i<5
  · have h : i<(input b).length := q
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by
      rw [List.length_ofFn];exact Nat.mul_lt_mul_of_pos_left q z),List.getElem_ofFn]
    simp [Nat.mul_mod_right,Nat.mul_div_cancel_left _ z,h]
  rw [List.getElem?_eq_none (by change 5≤i;omega),List.getElem?_eq_none
    (by rw [List.length_ofFn];exact Nat.mul_le_mul_left _ (by omega))]

/-- All other input bits are arbitrary and the orbit depends only on b.
Every scheduled command bit matches its pin through the catch.
The alarm date has only two possible values at a fixed receiver. -/
theorem family (m r : Nat) (b : Bool) (extra : Nat → Bool) :
    Strobe.relay (board m (seed b)) m payload (padded b r extra) slots ∧
    Ends (boundary payload (padded b r extra)) (40*(2^r*5-5)+endAt b) ∧
    Column.initialPair (board m (seed b)) (11*caught b+247+286*m) ∧
    Column.Heartbeat.breaks (board m (seed b)) (11*caught b+248+286*m) := by
  obtain ⟨u,e,a⟩ := observedPair m b
  have g := projection b r extra
  refine ⟨Strobe.enlarge (by decide) g u,?_,a⟩
  have f := Stride.expandedEnd (P:=payload) (by decide) g e (by cases b <;> decide)
  rw [g.width] at f
  exact f

end Trial

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
