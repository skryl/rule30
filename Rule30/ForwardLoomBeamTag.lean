import Rule30.ForwardLoomBeamTrigger

/-! The live source stays silent at the last head forever.
Inverting a single generated contact at any head produces
both alarms for actual empty groups, including the first.
The diagnostic claim covers any chosen finite horizon. -/
namespace Rule30.ForwardLoom.Beam.Tag
open HiddenTile.Holly.Home.Nine
open Selvedge.Tag (amount data point empty)
open Bobbin (entry program span pads halt stride)

def board (d m : Nat) (b : Bool) (w p : Nat) := source (data d m b) w p
def signal (d m : Nat) (b : Bool) (w p t : Nat) :=
  ∃s,t=dist w p+s ∧ empty d m b s
def test (d m l w p r : Nat) := trial (data d m true) w p r (writeAt d l)
def date (d w p : Nat) := dist w p+(24574+(stride*halt d+952))

variable {d m l w p r t k : Nat}

theorem finish (d m : Nat) (b : Bool) (w p t : Nat) :
    (found (board d m b w p) t ↔ signal d m b w p t) ∧
    (detector.fires (run (board d m b w p) t) ↔ signal d m b w p t) := by
  have a := starts (bounded d m b) (Selvedge.Tag.starts d m b) w p t
  simpa only [dates,Selvedge.Tag.startsAt] using a

theorem untouched (d m w p t : Nat) :
    ¬found (board d m true w p) t ∧ ¬detector.fires (run (board d m true w p) t) :=
  (silent d m).off (bounded d m true) (Selvedge.Tag.starts d m true) w p t

theorem before (d : Nat) (a : l≤pads d) : age d l<halt d := by
  have := Bobbin.count d
  unfold age span
  omega

theorem wrote (a : l≤pads d) (h : age d l<m) (q : r≤p) (b : writeAt d l≤w) :
    let t := launch w p r (writeAt d l)
    let x := run (board d m true w p) t
    x (loc w r 7)=false ∧ test d m l w p r t=invert x (loc w r 7) := by
  refine ⟨(transfer (bounded d m true) (w:=w) (t:=writeAt d l) (j:=7)
    q (by omega)).trans (turns a h).1,?_⟩
  dsimp only
  rw [test,event _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,run]
  rfl

theorem reads (a : l≤pads d) (h : age d l<m) (q : r≤p) (u : l≤k) (z : k≤pads d)
    (e : age d k≤m) (b : writeAt d k≤w) :
    run (board d m true w p) (arrive w p (writeAt d k)) 7=false ∧
    test d m l w p r (arrive w p (writeAt d k)) 7=true := by
  constructor
  · rw [board,arrive,run_add,(arrives (bounded d m true) w p).1]
    exact Selvedge.Tag.stored _ _ _ z e
  have a1 : writeAt d l≤writeAt d k := by unfold writeAt age Selvedge.Tag.point stride;omega
  rw [test,show arrive w p (writeAt d k)=
      arrive w p (writeAt d l)+(writeAt d k-writeAt d l) by unfold arrive;omega,
    later (bounded _ _ _) q _ _ (by omega)]
  exact value a h u z e

theorem changedAt (a : l≤pads d) (h : age d l<m) (q : r≤p)
    (b : writeAt d l+4964≤w) (c : t+4964≤dist w p+w) :
    (vertical (test d m l w p r) t ↔ signal d m false w p t) ∧
    (detector.fires (test d m l w p r t) ↔ signal d m false w p t) := by
  by_cases v : t<arrive w p (writeAt d l)
  · have no : ¬signal d m false w p t := by
      rintro ⟨_,rfl,j,_,rfl,e⟩
      have := ((Selvedge.Tag.absent _ _ _).mp e).2
      have := before d a
      unfold arrive writeAt Selvedge.Tag.point stride at v
      omega
    have z := opening (bounded d m true) (Selvedge.Tag.starts d m true) (silent d m)
      q (k:=visit d l-1) (by have := (limits h).1;omega)
      (by rw [time,Nat.sub_add_cancel (by unfold visit;omega)]) b (gap a h) v
    exact ⟨iff_of_false z.1 no,iff_of_false z.2 no⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
  have z := effect (bounded d m true) q s
    (w:=w) (u:=writeAt d l) (by unfold arrive at c;omega)
  dsimp only at z
  rw [test,z.1,z.2,←show changed d m l=target (data d m true) (writeAt d l) by rfl,
    hears a h,warns a h,signal,arrive,Nat.add_assoc]
  simp

theorem initial (a : l≤pads d) (h : halt d<m) (q : r≤p)
    (b : 24574+(stride*halt d+952)+4964≤w) (u : t≤date d w p) :
    (vertical (test d m l w p r) t ↔ t=date d w p) ∧
    (detector.fires (test d m l w p r t) ↔ t=date d w p) := by
  have v := before d a
  have z := changedAt (m:=m) a (by omega) q (w:=w) (t:=t)
    (by unfold writeAt Selvedge.Tag.point stride;unfold stride at b;omega)
    (by unfold date at u;omega)
  rw [z.1,z.2,and_self]
  constructor
  · rintro ⟨_,rfl,k,_,rfl,e⟩
    have := ((Selvedge.Tag.absent _ _ _).mp e).2
    unfold date stride at *
    omega
  exact fun e => ⟨_,e,halt d,h,rfl,(Selvedge.Tag.absent _ _ _).mpr ⟨rfl,Nat.le_refl _⟩⟩

end Rule30.ForwardLoom.Beam.Tag
