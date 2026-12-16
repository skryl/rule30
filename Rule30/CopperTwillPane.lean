import Rule30.CopperTwillLight

/-! Four reversible Switch commands expose every Boolean function of a one-bit carry. Their inverses restore the entire three-state register. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

abbrev Lens := Bool → Bool

def lens (a b : Bool) : Command :=
  match a,b with
  | true,true => id
  | false,false => fun s => match s with
    | .first => .third
    | .second => .second
    | .third => .first
  | true,false => fun s => match s with
    | .first => .first
    | .second => .third
    | .third => .second
  | false,true => fun s => match s with
    | .first => .third
    | .second => .first
    | .third => .second

def display (f : Lens) := lens (f true) (f false)
def restore (f : Lens) : Command :=
  if !f true && f false then Op.cycle.act else display f

theorem backs (f : Lens) (s : State) : restore f (display f s)=s := by
  unfold restore display
  cases f true <;> cases f false <;> cases s <;> rfl

def early (f : Lens) : Tape := [.swap,.swap,last (f true == f false)]

theorem ops (f : Lens) : block (display f)=early f++[last (f true)] := by
  unfold early display
  cases f true <;> cases f false <;> rfl

theorem earlySize (f : Lens) : (early f).length=3 := rfl

theorem truth (f : Lens) (q : Bool) :
    (f true ^^ decide ((early f).foldl act (pin q)=.third))=f q := by
  unfold early
  cases q <;> cases f true <;> cases f false <;> rfl

theorem observeRaw (u v : Tape) (a : Bool) :
    let w := u++last a::v
    let i := atSite (front (coast w.length) (last a::v))
    run (row w .first) (78*u.length+5) i=(a ^^ decide (u.foldl act .first=.third)) := by
  obtain ⟨x,h,p⟩ := process u (w:=last a::v) (n:=coast (u++last a::v).length)
    (packet _ .first)
  dsimp only
  rw [row,planted,ForwardLoom.Toggle.above _ _ _ _ (by
    simp only [ForwardLoom.Toggle.ray,duration,atSite,site,front,List.length_append,
      List.length_cons,coast];omega),run_add,base,p]
  exact light a h

def before (u : Script) (f : Lens) :=
  padded 0 u++Weft.idle (22*count 0 u.length)++early f

theorem parts (u v : Script) (f : Lens) :
    padded 0 (u++display f::v)=before u f++last (f true)::padded (Weft.next (count 0 u.length)) v := by
  rw [Weft.concat,padded,ops,before]
  simp only [List.append_assoc,List.singleton_append]

theorem beforeSize (u : Script) (f : Lens) :
    (before u f).length=23*count 0 u.length+3 := by
  rw [before,List.length_append,List.length_append,Weft.idleSize,Weft.strip,earlySize]
  omega

theorem beforeState (u : Script) (f : Lens) (q : Bool)
    (h : u.foldl applyTo .first=pin q) :
    (f true ^^ decide ((before u f).foldl act .first=.third))=f q := by
  rw [before,List.foldl_append,List.foldl_append,Weft.neutral,Weft.effect,h,truth]

end Rule30.Copper.Twill
