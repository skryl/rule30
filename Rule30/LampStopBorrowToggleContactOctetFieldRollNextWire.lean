import Rule30.LampStopBorrowToggleContactOctetFieldRollNextResume

/-!
The fixed observer examines only sites 0 through 96.
Only two adjacent sites in the initial configuration carry
the input pair. The continuation may have a finite program
with fixed exteriors or be an arbitrary infinite stream.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

open HiddenTile.Restart (Past)

private theorem carry {x y : Row} (h : ∀i,0≤i → i≤96 → x i=y i) : alarm x → alarm y := by
  rintro (⟨⟨g,⟨p,q⟩⟩,z,a,b⟩|w)
  · left
    refine ⟨⟨(h 0 (by decide) (by decide)).symm.trans g,?_,?_⟩,
      (h 44 (by decide) (by decide)).symm.trans z,?_,?_⟩
    · exact fun i l=>(p i l).trans (h _ (by omega) (by omega))
    · exact (h _ (by decide) (by decide)).symm.trans q
    · exact fun i l=>(a i l).trans (h _ (by omega) (by omega))
    exact fun i l=>(b i l).trans (h _ (by omega) (by omega))
  right
  rw [watching] at w ⊢
  exact fun i=>(h _ (by omega) (by omega)).symm.trans (w i)

theorem locality {x y : Row} (h : ∀i,0≤i → i≤96 → x i=y i) : alarm x ↔ alarm y :=
  ⟨carry h,carry (fun i a b=>(h i a b).symm)⟩

theorem sourceBits (c : Bool) (k : Nat) (v : Row) (x y : Bool) :
    let z := route c k v x y
    let j := 4-anchor c k
    z j=x ∧ z (j+1)=y ∧ ∀a b i,i≠j → i≠j+1 → z i=route c k v a b i := by
  have p := raw (duct c k v) false true x y
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [route,passage,shift,Int.sub_add_cancel]
    exact p.2.2.1
  · rw [route,passage,shift,show 4-anchor c k+1+anchor c k=5 by omega]
    exact p.2.2.2.1
  intro a b i u e
  simp only [route,passage,shift,board,if_neg (show i+anchor c k≠4 by omega),
    if_neg (show i+anchor c k≠5 by omega)]

theorem western (c : Bool) (k : Nat) (w : List Write.Op) (s x y : Bool) :
    Past (route c k (Write.Finite.install w s) x y)
      (-267-1152*↑w.length-4*↑(date c k)) := by
  have a : Past (shift (Write.Finite.install w s) (-80)) (57-1152*↑w.length) := by
    intro i l
    rw [shift,(Write.Finite.frontiers w s).1 _ (by omega)]
    congr 1
    exact propext ⟨fun _=>by omega,fun _=>by omega⟩
  have b : Past (lower c (Write.Finite.install w s)) (-267-1152*↑w.length) := by
    have z := a.underneath (j:=81) (by omega) (clock c) 81
    rw [show (57:Int)-1152*↑w.length-4*↑(81:Nat)= -267-1152*↑w.length by omega] at z
    exact z
  intro i l
  rw [before _ _ _ _ _ _ (by omega)]
  exact b.underneath (j:=0) (by omega) (drive c) (date c k) _ l

theorem eastern (c : Bool) (k : Nat) (v : Row) (x y : Bool) (i : Int) (l : 0≤i) :
    route c k v x y i=station c k x y i := by
  have a : 201≤i+anchor c k := by unfold anchor date time cycle count;omega
  simp only [station,shift,origin,route,passage,board,if_neg (show ¬i+anchor c k<0 by omega)]

theorem constant (c : Bool) (k : Nat) (v : Row) (x y : Bool) (i : Int) (l : 0≤i) :
    route c (preset c k) v x y i=ether i :=
  (eastern _ _ _ _ _ i l).trans (same c k x y i l)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
