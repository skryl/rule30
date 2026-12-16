import Rule30.CompassBellApertureSevenSoundPortRivetLedgerCounts

/-! For fixed lengths the two physically installed half-rows
are selected independently. The second field lies to the west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace

def start (n : Nat) : Int := 533*↑(n+1:Nat)+1
def divide (n a b : Nat) := origin n (a+b) b+828*↑b
def whole (n a b : Nat) := launch n (a+b) b+234

theorem upper (n k : Nat) (u v : Data) (i : Int)
    (a : beginAt n (u++v).length k u.length≤i) :
    seed n k (u++v) i=
      let j:=launch n (u++v).length k
      if i<j then (HiddenTile.Balance.image 0 (Pace.path u)).testBit
        (i-beginAt n (u++v).length k u.length).toNat else
      if i<j+234 then (HiddenTile.initial false).testBit (i-j).toNat else false := by
  dsimp only
  split
  next l =>
    have g := (installed n k (u++v)).1
    rw [parts] at g
    have h := HiddenTile.Balance.strip g
    rw [Pace.length] at h
    have e := h (i-beginAt n (u++v).length k u.length).toNat (by unfold beginAt at *;omega)
    rwa [show launch n (u++v).length k-↑(828*u.length:Nat)+
      ↑(i-beginAt n (u++v).length k u.length).toNat=i by unfold beginAt at *;omega] at e
  next l =>
    rw [seed,if_neg (by unfold launch at l;omega),if_neg l]

theorem lower (n k : Nat) (u v : Data) (i : Int)
    (a : i<beginAt n (u++v).length k u.length) :
    seed n k (u++v) i=
      let j:=origin n (u++v).length k
      if i<j then base n (u++v).length k i else
      (HiddenTile.Balance.image 0 (Pace.path v)).testBit (i-j).toNat := by
  dsimp only
  split
  next l => exact shared n k (u++v) i l
  next l =>
    have g := remainder n k u v
    have h := HiddenTile.Balance.strip (r:=[]) (by
      rw [List.append_nil];exact g :
      Cold (seed n k (u++v)) (beginAt n (u++v).length k u.length) 0 (Pace.path v++[]))
    rw [Pace.length,show beginAt n (u++v).length k u.length-↑(828*v.length:Nat)=
      origin n (u++v).length k by unfold beginAt launch;rw [List.length_append];omega] at h
    have e := h (i-origin n (u++v).length k).toNat (by
      unfold beginAt launch at a;rw [List.length_append] at a l ⊢;omega)
    rwa [show origin n (u++v).length k+↑(i-origin n (u++v).length k).toNat=i by omega] at e

theorem cut (n : Nat) (u v : Data) :
    beginAt n (u++invert v).length v.length u.length=divide n u.length v.length := by
  simp only [beginAt,launch,divide,List.length_append,invert,List.length_map]
  omega

theorem sameWest (n : Nat) (u v w : Data) (l : u.length=w.length) :
    Below (compare n u v) (compare n w v) (divide n u.length v.length) := by
  intro i a
  unfold compare inputs
  rw [lower _ _ _ _ _ (by rw [cut];exact a),lower _ _ w _ _ (by rw [cut,←l];exact a)]
  simp only [List.length_append,l]

theorem sameEast (n : Nat) (u v w : Data) (l : v.length=w.length)
    (i : Int) (a : divide n u.length v.length≤i) :
    compare n u v i=compare n u w i := by
  unfold compare inputs
  rw [upper _ _ _ _ _ (by rw [cut];exact a),upper _ _ u (invert w) _ (by rw [cut,←l];exact a)]
  simp only [List.length_append,invert,List.length_map,l]

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
