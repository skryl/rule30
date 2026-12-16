import Rule30.PentaTollSwiftPeriod

/-! For two possible output words, all that must be stored
is a six-way header choice and three fixed output labels. -/
namespace Rule30.Penta.Toll.Swift
open Chart (Pair)
set_option Elab.async false
variable {α : Type}

inductive Shape (a : α) : Bool → List α → List α → Prop
  | skip : Shape a false [] []
  | low (x : α) : Shape a false [x] []
  | high (y : α) : Shape a false [] [y]
  | one (x y : α) : Shape a false [x] [y]
  | three (x y z : α) : Shape a false [x,y,z] [x,y,z]
  | stop : Shape a true [a] [a]

structure Panel (α : Type) where
  mode : Kind
  a : α
  b : α
  c : α

def select (a : α) : Bool → List α → List α → Panel α
  | true,_,_ => ⟨.stop,a,a,a⟩
  | false,[],[] => ⟨.skip,a,a,a⟩
  | false,[x],[] => ⟨.oneLow,a,a,x⟩
  | false,[],[y] => ⟨.oneHigh,a,y,a⟩
  | false,[x],[y] => ⟨.choose,a,y,x⟩
  | false,[x,y,z],_ => ⟨.triple,x,y,z⟩
  | _,_,_ => ⟨.skip,a,a,a⟩

def lit (a : α) (b : Bool) := if b then some a else none
def Panel.list (v : Panel α) (p : Pair) :=
  [lit v.a (v.mode.first.early p),lit v.b (v.mode.first.late p),lit v.c (v.mode.second.late p)]
def Panel.atIndex (v : Panel α) (i : Nat) := if i=0 then v.a else if i=1 then v.b else v.c

variable {a : α} {l r : List α} {f : Bool}

theorem Shape.mark (g : Shape a f l r) : ((select a f l r).mode==.stop)=f := by
  cases g <;> rfl

theorem Shape.labels (g : Shape a f l r) (q b : Bool) :
    Pitch.strip ((select a f l r).list (q,b))=
      if b then (if q then r else l) else [] := by
  cases g <;> cases q <;> cases b <;> rfl

end Rule30.Penta.Toll.Swift
