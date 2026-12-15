import Rule30.TwoFiveFourth

/-!
The four measured writes are consecutive cells of a single
right-moving ray. The polarity pattern is fixed by digit position.
-/
namespace Rule30.Two.Feedback.Five.Fourth
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
open Triple (ready)
set_option Elab.async false

def widthA (p : Stage) (s : State) := [10,10,9,8,12,7,8,7,9,11,9,8,8,8,10][5*p.val+s.val]!
def widthB (p : Stage) (s : State) := [13,10,12,9,12,7,10,9,10,7,11,10,10,9,10][5*p.val+s.val]!
def planA (p : Stage) (s : State) := ["33313","13333","33331","13333","31333","33331","1133113","13333","13333","31333","33331","1133311","13333","13333","33331"][5*p.val+s.val]!
def planB (p : Stage) (s : State) := ["33313","13333","33331","33313","33313","31333","13333","33331","13333","13333","31333","33313","13333","13333","13333"][5*p.val+s.val]!
def plan (p : Stage) (s : State) (i : Fin 4) :=
  [["3","13","131","33"],
   ["3","13","113","33"],
   ["3","13","131","33"],
   ["3","13","131","33"],
   ["3","13","131","33"],
   ["11","3","13","131"],
   ["11","3","13","113"],
   ["11","3","13","113"],
   ["11","3","13","113"],
   ["11","3","13","131"],
   ["3","13","131","33"],
   ["3","31","113","33"],
   ["3","13","113","33"],
   ["3","13","113","33"],
   ["3","13","131","33"]][5*p.val+s.val]![i.val]!

def first (p : Stage) (s : State) := join 1 19 (pre p) (packet s)
def second (p : Stage) (s : State) := join 1 19 (key p) (evolve (first p s) 13)
def word (p : Stage) (s : State) (d : Bool) := join 1 19 (literal p d) (evolve (second p s) 13)
def delay (p : Stage) := if p=1 then 2 else 3
def sign (p : Stage) (i : Fin 4) := [3,5,2][p.val]!.testBit i.val

private theorem opening (p : Stage) (s : State) :
    let a := Stride.parse (planA p s)
    let b := Stride.parse (planB p s)
    Stride.elapsed a=13 ∧
    Stride.checkSteps (evolve (first p s) 13) (widthA p s) 27 (first p s) a=true ∧
    Stride.elapsed b=13 ∧
    Stride.checkSteps (evolve (second p s) 13) (widthB p s) (19+widthA p s) (second p s) b=true :=
  by decide +revert +kernel

set_option maxHeartbeats 4000000 in
private theorem clear (p : Stage) (s : State) (d : Bool) (i : Fin 4) :
    let t := delay p+i.val
    let r := word p s d
    let v := Stride.parse (plan p s i)
    Stride.elapsed v=t ∧ Stride.checkSteps (evolve r t) 19 (19+widthB p s) r v=true :=
  by decide +revert +kernel

private theorem actual (p : Stage) (q : State) (d : Bool) :
    let e := flags p q
    let r := word p (packetCode p q) d
    let cell := fun i : Fin 4 => (evolve r (delay p+i.val)).testBit 18 ^^ sign p i
    (r.testBit 18 ^^ decide (p=0))=d ∧
    cell 0=(d ^^ e.a) ∧ cell 1=(d ^^ e.a ^^ e.b) ∧
    cell 2=(d ^^ e.a ^^ e.b ^^ e.c) ∧ cell 3=(d ^^ e.a ^^ e.b ^^ e.c ^^ e.d) :=
  by decide +revert +kernel

variable {x y : Row} {s q : State} {p : Stage} {d : Bool}

private theorem advance13 {n m v r : Nat} {z : List Bool} (a : Has x (-19) n v)
    (e : Stride.elapsed z=13) (b : Stride.checkSteps r m n v z=true) :
    Has (frame x 1) 0 m r := by
  have h := Stride.sound a b
  rw [e] at h
  intro i hi
  rw [h i hi,frame]
  congr 1
  omega

theorem supplied (h : (raw p d).Live x y s) :
    Has (frame x 2) (-19) (19+widthB p s) (word p s d) ∧
    LeftEq (frame (frame x 2) 1) (Dense.load [140453,140453] y) := by
  have b := safe p d
  simp only [codes,List.all_cons,Bool.and_eq_true] at b
  let z := Dense.load [140453,140453] y
  obtain ⟨k,l⟩ := ready h.data b.1 (y:=(Dense.cmd (key p)).load
    ((Dense.cmd (literal p d)).load z)) h.base
  obtain ⟨f,g,u,v⟩ := opening p s
  obtain ⟨w,m⟩ := ready (advance13 k f g) b.2.1 l
  rw [show 2=1+1 by rfl,frame_add]
  exact ready (advance13 w u v) b.2.2.1 m

theorem opened (h : (raw p d).Live x y s) :
    Has (frame x 2) (-19) (19+widthB p s) (word p s d) := (supplied h).1

def source (p : Stage) (x : Row) := frame x 2 (-1) ^^ decide (p=0)
def ray (z : Row) (t : Nat) := run z t (↑t-1)
def read (p : Stage) (i : Fin 4) (x : Row) :=
  ray (frame x 2) (delay p+i.val) ^^ sign p i

theorem feeds (z : Row) (t : Nat) :
    ray z (t+1)=(ray z t ^^ (run z t t || run z t (↑t+1))) := by
  rw [ray,show (↑(t+1:Nat):Int)-1=↑t by omega]
  rfl

theorem sample (h : (raw p d).Live x y s) (i : Fin 4) :
    read p i x=((evolve (word p s d) (delay p+i.val)).testBit 18 ^^ sign p i) := by
  obtain ⟨a,g⟩ := clear p s d i
  have z := Stride.sound (opened h) g
  rw [a] at z
  rw [read,ray,z 18 (by decide)]
  congr 2
  omega

theorem digit (h : (raw p d).Live x y (packetCode p q)) :
    let e := flags p q
    source p x=d ∧ read p 0 x=(d ^^ e.a) ∧ read p 1 x=(read p 0 x ^^ e.b) ∧
      read p 2 x=(read p 1 x ^^ e.c) ∧ read p 3 x=(read p 2 x ^^ e.d) := by
  have a := (opened h) 18 (by omega)
  rw [show (-19:Int)+↑(18:Nat)= -1 by decide] at a
  obtain ⟨k,l,g,m,r⟩ := actual p q d
  dsimp only at l g m r ⊢
  rw [source,←a,sample h,sample h,sample h,sample h,k,l,g,m,r]
  simp

end Rule30.Two.Feedback.Five.Fourth
