import Rule30.TwoFiveTripleStation

/-!
Alternative entry supporting zero to three actual requests on one
literal tape. A different first gate accepts all four launch labels.
The second and higher gates are shared with the three-entry version.
-/
namespace Rule30.Two.Feedback.Five.Triple.Four
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
open Tandem (take)
set_option Elab.async false

abbrev Amount := Fin 4

def B (k : Amount) := decide (k=3)
def C (k : Amount) := decide (2≤k.val)
def F (k : Amount) := decide (k≠0)
def start (k : Amount) : State := [1,0,2,4][k.val]!

def literal (d : Bool) := if d then 164456 else 426600
def codes (d : Bool) := [456361,literal d,140453]
def response (d : Bool) (s : State) : State :=
  [0,4,1,3,3,4,4,0,1,1][5*d.toNat+s.val]!
private def plans (d : Bool) (s : State) : Dense.Steps :=
  [[(10,"33313"),(10,"31333"),(10,"13333")],
   [(10,"13333"),(10,"13333"),(12,"31333")],
   [(9,"13333"),(8,"33133"),(10,"13333")],
   [(9,"13333"),(8,"13333"),(8,"13333")],
   [(12,"31333"),(11,"13333"),(13,"33331")],
   [(10,"33313"),(11,"33313"),(11,"13333")],
   [(10,"13333"),(11,"13333"),(12,"13333")],
   [(9,"13333"),(7,"13333"),(8,"33313")],
   [(9,"13333"),(9,"13333"),(10,"13333")],
   [(12,"31333"),(9,"13333"),(10,"13333")]][5*d.toNat+s.val]!

theorem safe (d : Bool) : (codes d).all Dense.safe=true := by decide +revert +kernel

set_option maxHeartbeats 2000000 in
private theorem checked (d : Bool) (s : State) :
    Five.check (response d s) (codes d) (plans d s) 8 (packet s)=true :=
  by decide +revert +kernel

def raw (d : Bool) : Device where
  tape := codes d
  action := response d
  safe := safe d
  run := fun {_ _ s} h =>
    Five.run_all (qs:=codes d) (ps:=plans d s) (s:=response d s)
      (safe d) h.base h.data (checked d s)

def remap (s : State) : State := [1,2,1,4,0][s.val]!
def gate (d : Bool) := (raw d).seq (Device.map remap)

theorem duration (d : Bool) : (gate d).cost=13 := by
  rw [gate,Device.cost_seq,Device.cost_map];rfl

theorem next (d : Bool) (k : Amount) :
    Legal 1 (take d (B k)) (take (d ^^ B k) (C k)) (take (d ^^ B k ^^ C k) (F k))=true :=
  by decide +revert +kernel

theorem action (d : Bool) (k : Amount) :
    (gate d).action (start k)=
      label 1 (take d (B k)) (take (d ^^ B k) (C k)) (take (d ^^ B k ^^ C k) (F k)) := by
  rw [gate,Device.apply_seq,Device.apply_map]
  change remap (response d (start k))=_
  decide +revert +kernel

def width (s : State) := [10,10,9,9,12][s.val]!
def path (s : State) := ["33313","13333","13333","13333","31333"][s.val]!
def checkpath (s : State) := if s=0 then "31" else "13"
def prepared (s : State) := evolve (join 1 19 456361 (packet s)) 13
def word (d : Bool) (s : State) := join 1 19 (literal d) (prepared s)

private theorem prep (s : State) :
    let z := Stride.parse (path s)
    Stride.elapsed z=13 ∧
    Stride.checkSteps (prepared s) (width s) 27 (join 1 19 456361 (packet s)) z=true :=
  by decide +revert +kernel

private theorem carry (d : Bool) (s : State) :
    let z := Stride.parse (checkpath s)
    let w := word d s
    Stride.elapsed z=4 ∧ Stride.checkSteps (evolve w 4) 21 (19+width s) w z=true :=
  by decide +revert +kernel

private theorem digits (d : Bool) (k : Amount) :
    let w := word d (start k)
    w.testBit 18=(!d) ∧ (evolve w 3).testBit 18=(d ^^ B k) ∧
    ((evolve w 3).testBit 19 || (evolve w 3).testBit 20)=C k ∧
    ((evolve w 4).testBit 19 || (evolve w 4).testBit 20)=(!(F k)) :=
  by decide +revert +kernel

variable {x y : Row} {k : Amount} {d : Bool} {s : State}

theorem opened (h : (gate d).Live x y s) :
    Has (frame x 1) (-19) (19+width s) (word d s) := by
  let v := Dense.load [140453] (Dense.load (Device.map remap).tape y)
  have a := safe d
  rw [codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at a
  have g := (Device.Live.split (d:=raw d) (e:=Device.map remap) h).1.base
  obtain ⟨l,r⟩ := ready h.data a.1 (y:=(Dense.cmd (literal d)).load v) g
  obtain ⟨t,o⟩ := prep s
  have w := Stride.sound l o
  rw [t] at w
  have e : Has (frame x 1) 0 (width s) (prepared s) := by
    intro i hi
    rw [w _ hi,frame]
    congr 1
    omega
  exact (ready e a.2.1 r).1

theorem digit (h : (gate d).Live x y (start k)) :
    let z := frame x 1
    z (-1)=(!d) ∧ run z 3 2=(d ^^ B k) ∧
    (run z 3 3 || run z 3 4)=C k ∧ run z 4 3=(run z 3 2 ^^ C k) ∧
    (run z 4 4 || run z 4 5)=(!(F k)) ∧ (!run z 5 4)=(run z 4 3 ^^ F k) := by
  have w := opened h
  have b : ∀ i : Amount, 27≤19+width (start i) := by decide +kernel
  have r := w.after (m:=21) 3 (b k)
  obtain ⟨e,a⟩ := carry d (start k)
  have t := Stride.sound w a
  rw [e] at t
  obtain ⟨j,u,m,n⟩ := digits d k
  let z := frame x 1
  have g : (run z 3 3 || run z 3 4)=C k := by
    rw [r 19 (by decide),r 20 (by decide)] at m
    exact m
  have f : (run z 4 4 || run z 4 5)=(!(F k)) := by
    rw [t 19 (by decide),t 20 (by decide)] at n
    exact n
  refine ⟨(w 18 (by have := b k;omega)).symm.trans j,(r 18 (by decide)).symm.trans u,g,?_,f,?_⟩
  · change (run z 3 2 ^^ (run z 3 3 || run z 3 4))=_
    rw [g]
  change (!(run z 4 3 ^^ (run z 4 4 || run z 4 5)))=_
  rw [f]
  simp [z]

end Rule30.Two.Feedback.Five.Triple.Four
