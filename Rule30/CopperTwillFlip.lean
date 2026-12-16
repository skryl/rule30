import Rule30.CopperTwillRead

/-! A one-cell diagnostic edit changes a live carry without touching the display controls, including the western controller for later reads. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
open ForwardLoom.Toggle (join)
open Skein (altered tip change)

theorem turn {x : Row} {n : Nat} {q : Bool} (r v : Tape) (a : Bool)
    (h : Packet x (front n (Op.swap::r++last a::v)) (pin q)) :
    run (load n (Op.swap::r++last a::v) (change x (front n (Op.swap::r++last a::v))))
      (78*(Op.swap::r).length+5) (atSite (front n (last a::v)))=
      (a ^^ decide ((Op.swap::r).foldl act (pin (!q))=.third)) := by
  rw [List.cons_append] at h ⊢
  obtain ⟨y,g,e⟩ := Skein.moveOne h
  obtain ⟨z,p,d⟩ := process r g
  rw [List.length_cons,Nat.mul_succ,Nat.add_comm (78*r.length) 78,run_add,run_add,e,d]
  exact light a p

theorem raw (u r v : Tape) (a q : Bool) (h : u.foldl act .first=pin q) :
    let w := Op.swap::r++last a::v
    let l := (u++w).length
    let y := altered (row (u++w) .first) (78*u.length) (tip l w.length)
    y (78*(u++Op.swap::r).length+5) (atSite (front (coast l) (last a::v)))=
      (a ^^ decide ((Op.swap::r).foldl act (pin (!q))=.third)) := by
  obtain ⟨y,p,g⟩ := Skein.rewrite u (w:=Op.swap::r++last a::v) (a:=true) (packet _ _)
  change Packet _ _ (u.foldl act .first) at p
  rw [h] at p
  rw [show pin true=.first from rfl] at g
  dsimp only
  have e (n d : Nat) (w : Tape) (y : Row) :
      switchBit (join (load (coast n) w y) d) (tip n w.length)=
        join (load (coast n) w (change y (front (coast n) w))) d :=
    Skein.unfoldBit _ _ _ _
  rw [altered,show 78*(u++Op.swap::r).length+5=78*u.length+(78*(Op.swap::r).length+5) by
      rw [List.length_append];omega,if_neg (by omega),Nat.add_sub_cancel_left,row,g,e,
    ForwardLoom.Toggle.above _ _ _ _ (by
      simp only [ForwardLoom.Toggle.ray,duration,atSite,site,front,List.length_append,
        List.length_cons,coast];omega)]
  exact turn r v a p

def rest (u w : Script) (f : Lens) :=
  padded (count 0 u.length) w++Weft.idle (22*count 0 (u++w).length)++early f

theorem lead (u w : Script) (p : 0<u.length) (f : Lens) :
    ∃r,rest u w f=Op.swap::r := by
  rw [rest]
  cases w with
  | cons g w =>
    obtain ⟨r,e⟩ := Skein.starts u p g w
    rw [e,List.cons_append,List.cons_append];exact ⟨_,rfl⟩
  | nil =>
    rw [padded,List.nil_append,Weft.idle]
    cases 22*count 0 (u++[]).length with
    | zero => exact ⟨_,rfl⟩
    | succ k => rw [List.replicate_succ,List.cons_append];exact ⟨_,rfl⟩

theorem frontPart (u w : Script) (f : Lens) :
    padded 0 u++rest u w f=before (u++w) f := by
  simp only [rest,before,Weft.concat,List.append_assoc]

end Rule30.Copper.Twill
