import Rule30.CopperSkeinAlarm

/-! At any interior instruction boundary, the live state can be read at raw sites and its first/second branch reversed with a single edit. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open Weft (Script)

theorem middleRaw (u v : Tape) :
    let i := atSite (front (coast (u++v).length) v)
    run (row (u++v) .first) (78*u.length) (i+6)=decide (u.foldl act .first=.second) := by
  obtain ⟨y,p,q⟩ := process (w:=v) (n:=coast (u++v).length) u (packet _ .first)
  dsimp only
  rw [row,planted,ForwardLoom.Toggle.above _ _ _ _
    (by simp only [ForwardLoom.Toggle.ray,duration,atSite,site,front,List.length_append];omega),
    base,q,load,fuse,if_neg (by omega)]
  exact middle p

theorem coordinate (u v : Script) :
    atSite (front (coast (padded 0 (u++v)).length) (padded (Weft.count 0 u.length) v))=
      place (u++v).length u.length := by
  have g := congrArg List.length (Weft.concat 0 u v)
  rw [List.length_append,Weft.strip,Weft.strip] at g
  rw [Weft.strip]
  unfold place atSite site front coast;omega

theorem indicators (u v : Script) :
    let i := place (u++v).length u.length
    let y := run (board (u++v) .first) (tick u.length)
    y (i+4)=decide (u.foldl applyTo .first=.first) ∧
    y (i+6)=decide (u.foldl applyTo .first=.second) := by
  have g := middleRaw (padded 0 u) (padded (count 0 u.length) v)
  dsimp only at g
  rw [←Weft.concat,coordinate,Weft.strip,Weft.effect] at g
  exact ⟨(Weft.read u v .first).1,g⟩

theorem starts (u : Script) (p : 0<u.length) (f : Command) (v : Script) :
    ∃ w, padded (count 0 u.length) (f::v)=Op.swap::w := by
  have g : 0<count 0 u.length := by
    cases u with
    | nil => simp at p
    | cons a u =>
      rw [List.length_cons,Weft.count]
      have b := Weft.countBound (Weft.next 0) u.length
      unfold Weft.next at b ⊢;omega
  rw [padded,Weft.idle,show 22*count 0 u.length=(22*count 0 u.length-1)+1 by omega,
    List.replicate_succ,List.cons_append,List.cons_append]
  exact ⟨_,rfl⟩

def demo (u v : Script) := altered (board (u++v) .first) (tick u.length)
  (place (u++v).length u.length+4)

theorem arm (u : Script) (p : 0<u.length) (f : Command) (v : Script)
    (a : Bool) (h : u.foldl applyTo .first=pin a) :
    let b := (f::v).foldl applyTo (pin (!a))
    let y := demo u (f::v)
    (b=.first → first y (date (u++f::v).length+15)) ∧
    (b≠.first → ¬report y) := by
  obtain ⟨w,e⟩ := starts u p f v
  have g := retarget (padded 0 u) w a (by rw [Weft.effect];exact h)
  dsimp only at g
  rw [show w.length+1=(Op.swap::w).length from rfl] at g
  rw [←e,←Weft.concat,Weft.effect] at g
  have c := coordinate u (f::v)
  unfold front at c
  rw [tip,c,Weft.strip,Weft.strip] at g
  rw [show duration (count 0 (u++f::v).length)=date (u++f::v).length by
      unfold duration date coast;omega] at g
  exact g

end Rule30.Copper.Skein
