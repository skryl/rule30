import Rule30.CopperWarpLink

/-! A diagnostic single-cell edit reverses the fixed-site report without restarting the detector or reprogramming the row. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open Queue.Flare.Copy renaming flip → switchBit
open Weft (onset detects)
private theorem reverseTail (u v : Tape) (x : Row) (q : Packet x (base (u++Op.swap::v)) .first) (a : Bool)
    (h : u.foldl act .first=pin a) :
    let n := (u++Op.swap::v).length
    let k := (Op.swap::v).length
    let z := planted (u++Op.swap::v) x
    let y := switchBit (run z (78*u.length)) (Skein.tip n k)
    let b := (Op.swap::v).foldl act (pin (!a))
    (b=.first → onset y (duration n-78*u.length+15)) ∧
    (b≠.first → ¬detects y) := by
  obtain ⟨y,p,g⟩ := Skein.rewrite u (w:=Op.swap::v) (a:=true) q
  change Packet _ _ (u.foldl act .first) at p
  rw [h] at p
  have z := Skein.behavior (by simp only [List.length_append,List.length_cons];omega) (Skein.carry p)
  dsimp only at z ⊢
  rw [g]
  have r (n d : Nat) (w : Tape) (y : Row) :
      switchBit (join (load (coast n) w y) d) (Skein.tip n w.length)=
        join (load (coast n) w (Skein.change y (front (coast n) w))) d :=
    Skein.unfoldBit _ _ _ _
  rw [r,show duration (u++Op.swap::v).length-78*u.length=
      78*(v.length+1)+26*coast (u++Op.swap::v).length by
      unfold duration;rw [List.length_append,List.length_cons];omega]
  exact z


namespace Link
variable (l : Link) {g : Bool}

theorem reverse (h : l.cmd.foldl applyTo .first=pin g) :
    (g=false → Skein.first l.edited (l.rig.span+15)) ∧
    (¬g=false → ¬Skein.report l.edited) := by
  have a := l.after
  apply Skein.stitch (x:=l.row) (t:=l.contact) l.point a
  · exact fun s y => Weft.absent l.rig.clear l.rig.ready s (fun _ => by omega)
  have z : 22*(l.d+1)=22*l.d+21+1 := by omega
  let v := Weft.idle (22*l.d+21)
  have eq : l.rest=.swap::v := by rw [rest,z];rfl
  have b := l.loaded
  rw [ops,eq] at b
  have r := reverseTail (build l.cmd) v l.rig.source b g (by rw [effect,h])
  dsimp only at r
  rw [←eq,rest,Weft.neutral,←rest,←ops,←l.reached] at r
  rw [show l.rig.span-l.contact=duration l.ops.length-78*(build l.cmd).length from
    Nat.add_sub_add_left _ _ _]
  change (_ → Weft.onset _ _) ∧ (_ → ¬Weft.detects _)
  constructor
  · intro e
    apply r.1
    rw [e];rfl
  intro e
  apply r.2
  cases g <;> simp [pin] at *

theorem toggled (h : l.cmd.foldl applyTo .first=pin g) :
    Skein.report l.edited ↔ g=false := by
  have a := l.reverse h
  exact ⟨fun b => Classical.byContradiction fun n => a.2 n b,fun e => ⟨_,(a.1 e).1⟩⟩

end Link

end Rule30.Copper.Warp
