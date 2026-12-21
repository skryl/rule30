import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeed
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDriveEdit

/-!
An exact pointwise description of the entire initial row. Each
site can read one bit of the operand list, either flag, or one
command bit. The first two fields use signed patterns. Command
slots use only constants and two positive copies.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
open RingScan Carry Shadow.Control Counter Growth
open Quartet.Stream (deck put prepend)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem put_agree {f h : Cards} {l : Nat} (w : Quartet.Card) (r : Nat)
    (e : ∀j<l,deck f 0 ((w.time+r)%15) j=deck h 0 ((w.time+r)%15) j) :
    ∀j<w.span+l,deck (put w f) 0 r j=deck (put w h) 0 r j := by
  intro j hj
  rw [Quartet.Positive.put_raw,Quartet.Positive.put_raw,Rec.concat,Rec.concat]
  split
  · rfl
  exact e _ (by omega)

theorem agree (f h : Cards) (p : List Quartet.Op) (r : Nat) :
    ∀j<Quartet.span p,deck (prepend p f) 0 r j=deck (prepend p h) 0 r j := by
  induction p generalizing r with
  | nil => exact fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  | cons w p ih => exact put_agree w.card _ (ih _)

theorem front (f h : Cards) (c : Bool) :
    ∀j<1201,raw c f j=raw c h j := by
  have u := put_agree Quartet.Port.enter 4 (agree f h (Quartet.selector c) _)
  rw [(Quartet.select false c).1] at u
  exact u

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (c : Bool)
  (u : Quartet.Positive.Bits)

def source (z : List Bool) (b : Bool) (g : List Control.Act) (c : Bool)
    (u : Quartet.Positive.Bits) (j : Nat) :=
  if j<start z.length g then Crop.operand z b j
  else if j<position z.length g then c
  else u ((j-position z.length g)/2626)

def tile (m : Nat) (g : List Control.Act) (a : Query) (j : Nat) (v : Bool) :=
  if j<start m g then
    Crop.tile m (Control.load (pad g) (outlet a Race.tail)) (start m g) j v
  else if j<position m g then raw v (fun _=>Quartet.Port.enter) (j-start m g)
  else let r := (j-position m g)%2626
       if r=222 ∨ r=225 then v else Quartet.Positive.block false (fun _=>false) r

theorem sites (j : Nat) :
    machine z b g a c u j=tile z.length g a j (source z b g c u j) := by
  unfold tile source
  by_cases d : j<start z.length g
  · rw [if_pos d,if_pos d,machine,row,Rec.concat,if_pos d]
    have e := Crop.projection z b (Control.load (pad g) (outlet a Race.tail)) (start z.length g) j
    rw [Crop.board,Cadence.tape,Crop.crop,if_pos (by unfold Crop.size;omega)] at e
    exact e
  rw [if_neg d,if_neg d]
  by_cases p : j<position z.length g
  · rw [if_pos p,if_pos p,machine,row,Rec.concat,if_neg d]
    exact front _ _ c _ (by unfold position at p;omega)
  rw [if_neg p,if_neg p]
  have e := projection z b g a c u ((j-position z.length g)/2626)
    ((j-position z.length g)%2626) (by omega)
  rw [show rayAt z.length g ((j-position z.length g)/2626)+(j-position z.length g)%2626=j by
    unfold rayAt;omega] at e
  exact e

theorem live :
    Rule30.run (RingScan.row (machine z b g a c u)) (moment z.length g)
      (location z.length g)=answer z b g a := by
  have e : ∀j<start z.length g,machine z b g a c u j=tape z b g a j :=
    fun _ h => if_pos h
  have h := Buffer.agree e (moment z.length g) (wire z.length g)
    (by unfold wire start Buffer.cut ray;omega)
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add] at h
  exact h.trans (pin z b g a).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
