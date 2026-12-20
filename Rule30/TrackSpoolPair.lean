import Rule30.TrackSpoolCascade

/-! Two complete second appendants with three independently optional
marks apiece. All 64 assignments of their final marks have exactly
the cyclic-tag pass as physical image. In the 00-derived singleton
frame the extra pair is absent. -/
namespace Rule30.TrackSpool.Window
open DoubleRelay.Bobbin Frame
set_option Elab.async false

def segment (a b c : Bool) := yHead blank true (true,a,b,c,true)
def image (a b c : Bool) := xHead blank 1 (false,a,b,c,true,true)

theorem combine (s t : Config)
    (a : (Code.pass s).phase=t.phase) (b : (Code.pass t).phase=t.phase) :
    Code.pass (append s t.tape)=append (Code.pass s) (Code.pass t).tape := by
  simp only [Code.pass,Code.rear] at a b
  simp only [append,Code.pass,Code.rear,List.length_append,←Code.add,Eight.emit.append,a,b]

theorem two (a b c e f g : Bool) :
    Code.pass (append (segment a b c) (segment e f g).tape)=
      append (image a b c) (image e f g).tape := by
  have p : ∀ a b c,Code.pass (segment a b c)=image a b c := maskHead
  rw [combine _ _ (by rw [p];rfl) (by rw [p];rfl),p,p]

variable (z : Int) (u : Frame) (a b c e f g : Bool)

theorem twoY (k : u≠again) :
    yTape (issue z u a b c true e f g true) (origin z u+367) 1=
      append (segment a b c) (segment e f g).tape := by
  have m : occupied u=true := by cases u <;> first | rfl | contradiction
  have s := issueStock z u a b c true e f g true
  have h := yView s (firstY z u a b c true e f g true) 0
  simp only [yTape,h,clean s,secondY,m,if_neg (show ¬1=0 by decide),
    show (1:Nat)-1=0 from rfl,show ∀ x j,tail x j true 0=[] from fun _ _ => rfl,
    List.append_nil,formY,show many (block true) 0=[] from rfl,append]
  rfl

theorem twoX :
    xTape (run (issue z u a b c true e f g true) 8) (origin z u+250) 3=
      append (image a b c) (image e f g).tape := by
  have s := outputStock z u a b c true e f g true
  have h := xView s (firstX z u a b c true e f g true) 1
  simp only [xTape,show min 3 1=1 by decide,h,clean s,secondX,if_neg (show ¬3<2 by decide),
    if_neg (show ¬3<3 by decide),show (3:Nat)-3=0 from rfl,show (1:Nat)-1=0 from rfl,
    show ∀ x j,tail x j false 0=[] from fun _ _ => rfl,List.append_nil,formX,
    show many (block false) 0=[] from rfl,append]
  rfl

theorem independent (k : u≠again) :
    xTape (run (issue z u a b c true e f g true) 8) (origin z u+250) 3=
      Code.pass (yTape (issue z u a b c true e f g true) (origin z u+367) 1) := by
  rw [twoX,twoY _ _ _ _ _ _ _ _ k,two]

end Rule30.TrackSpool.Window
