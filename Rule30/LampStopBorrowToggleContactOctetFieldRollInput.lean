import Rule30.LampStopBorrowToggleContactOctetFieldRollStation

/-!
The western patch is shared by all four inputs for any mode
and delay. Every board differs only on the two named input sites.
A cofinal family even fixes the spatial phase of the eastern stock
independently of the delay and mode.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8500

open HiddenTile.Restart (Past)

theorem inputs (c : Bool) (k : Nat) (x y : Bool) :
    let z := station c k x y
    let j := 4-anchor c k
    z j=x ∧ z (j+1)=y ∧ ∀a b i,i≠j → i≠j+1 → z i=station c k a b i := by
  have p := raw (west c k) false true x y
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [station,shift,Int.sub_add_cancel,origin]
    exact p.2.2.1
  · rw [station,shift,show 4-anchor c k+1+anchor c k=5 by omega,origin]
    exact p.2.2.2.1
  intro a b i u v
  rw [station,station,shift,shift,origin,origin]
  simp only [board,if_neg (show i+anchor c k≠4 by omega),
    if_neg (show i+anchor c k≠5 by omega)]

theorem left (c : Bool) (k : Nat) (x y : Bool) :
    Past (station c k x y) (-4*↑(date c k)) := by
  have u : Past wall 0 := fun _ _=>rfl
  have p := u.underneath (j:=0) (by decide) (drive c) (date c k)
  intro i l
  rw [earlier c x y k i (by omega)]
  exact p i (by omega)

theorem right (c : Bool) (k : Nat) (x y : Bool) (i : Int) (l : 0≤i) :
    station c k x y i=cold (i+anchor c k) := by
  have a : 201≤i+anchor c k := by unfold anchor date time cycle count;omega
  simp only [station,shift,origin,board,if_neg (show ¬i+anchor c k<0 by omega),
    if_neg (show i+anchor c k≠0 by omega),if_neg (show i+anchor c k≠3 by omega),
    if_neg (show i+anchor c k≠4 by omega),if_neg (show i+anchor c k≠5 by omega),
    if_neg (show i+anchor c k≠7 by omega),if_neg (show i+anchor c k≠8 by omega),
    if_neg (show ¬i+anchor c k<9 by omega)]

theorem rightPeriod (c : Bool) (k : Nat) (x y : Bool) (i : Int) (l : 0≤i) :
    station c k x y (i+20)=station c k x y i := by
  rw [right c k x y i l,right c k x y (i+20) (by omega),
    show i+20+anchor c k=i+anchor c k+20 by omega]
  exact stable (east false) 12287 _ (by unfold anchor date time cycle count;omega)

def preset (c : Bool) (k : Nat) := 5*k+2*c.toNat
def fixed (c : Bool) (k : Nat) (x y : Bool) := station c (preset c k) x y
def ether (i : Int) := cold (i+196606)

theorem same (c : Bool) (k : Nat) (x y : Bool) (i : Int) (l : 0≤i) :
    fixed c k x y i=ether i := by
  have u (m : Nat) : cold (i+196606+20*↑m)=cold (i+196606) := by
    induction m with
    | zero => rw [Int.natCast_zero,Int.mul_zero,Int.add_zero]
    | succ m ih =>
      rw [show i+196606+20*↑(m+1:Nat)=i+196606+20*↑m+20 by omega]
      exact (stable (east false) 12287 _ (by omega)).trans ih
  rw [fixed,right c _ x y i l,ether,
    show i+anchor c (preset c k)=i+196606+20*↑(196608*k+98304*c.toNat:Nat) by
      unfold anchor date time cycle count preset;omega]
  exact u _

theorem fromStart (c : Bool) (k : Nat) (x y : Bool) :
    let z := fixed c k x y
    let t := date c (preset c k)
    Past z (-4*↑t) ∧ (∀i,0≤i → z i=ether i) ∧
      (∀s,s<t → ¬fires (Rule30.run z s)) ∧
      (fires (Rule30.run z t) ↔ pick c x y=false) ∧
      (rang z ↔ pick c x y=false) :=
  ⟨left _ _ _ _,same _ _ _ _,fun _ l=>prior l,arrived _ _ _ _,detects _ _ _ _⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
