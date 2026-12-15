import Rule30.TwoFiveFourthDigit

/-!
A four-tick write on the Y ray. Whether the output is left alone
or flipped, three clock commands return the same lower tape and a
two-state carry. Flipping the written sum itself always flips that
carry, for all input packets, literals and arbitrary continuations.
-/
namespace Rule30.Two.Feedback.Five.Add.Write
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
set_option Elab.async false

def label (c : Bool) : State := if c then 2 else 3
def odd (s : State) := decide (s=2 ∨ s=3)
def carry (s : State) (b : Bool) := decide (s=1) || (odd s && b)
def lit (b : Bool) := 145269+262144*b.toNat
def rest := [140453,140453,140453]
def codes (b : Bool) := 426038::lit b::rest
def first (s : State) := join 1 19 426038 (packet s)
def word (s : State) (b : Bool) := join 1 19 (lit b) (evolve (first s) 13)
def patch (s : State) (d e : Bool) := evolve (word s d) 4 ^^^ (e.toNat <<< 18)

def pad (s : State) := [11,9,10,8,11][s.val]!
def planA (s : State) := ["33313","13333","13333","13333","31333"][s.val]!
def space (s : State) := [25,22,23,21,24][s.val]!
def planB (s : State) := ["13","13","13","13","13"][s.val]!
private def cert (s : State) (d e : Bool) : Nat × String × Dense.Steps :=
  [(14,"333",[(17,"31333"),(22,"33313"),(22,"33133")]),
   (12,"333",[(11,"13333"),(10,"13333"),(10,"33133")]),
   (13,"333",[(13,"1311331"),(16,"31333"),(12,"13333")]),
   (13,"333",[(13,"13333"),(11,"13333"),(12,"13333")]),
   (9,"13131",[(11,"13333"),(14,"33331"),(14,"13333")]),
   (9,"333",[(11,"13333"),(12,"13333"),(12,"33133")]),
   (9,"333",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (8,"333",[(10,"31333"),(12,"13333"),(12,"33133")]),
   (10,"333",[(12,"13333"),(16,"31333"),(12,"13333")]),
   (7,"333",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (7,"333",[(7,"33133"),(6,"31333"),(9,"31333")]),
   (9,"333",[(11,"13333"),(12,"13333"),(12,"33133")]),
   (9,"333",[(11,"13333"),(12,"13333"),(12,"33133")]),
   (8,"333",[(11,"31333"),(14,"33331"),(14,"13333")]),
   (8,"333",[(11,"31333"),(14,"33331"),(14,"13333")]),
   (9,"333",[(11,"13333"),(12,"13333"),(12,"33133")]),
   (10,"13311",[(9,"31333"),(9,"13333"),(8,"13333")]),
   (10,"333",[(9,"13333"),(10,"13333"),(10,"33133")]),
   (10,"333",[(12,"13333"),(16,"31333"),(12,"13333")]),
   (7,"333",[(7,"13333"),(6,"31333"),(9,"31333")])][4*s.val+2*d.toNat+e.toNat]!

theorem safe (d : Bool) : (codes d).all Dense.safe=true := by decide +revert +kernel

private theorem opening (s : State) (d : Bool) :
    let a := Stride.parse (planA s)
    let b := Stride.parse (planB s)
    let w := word s d
    Stride.elapsed a=13 ∧
    Stride.checkSteps (evolve (first s) 13) (pad s) 27 (first s) a=true ∧
    Stride.elapsed b=4 ∧
    Stride.checkSteps (evolve w 4) (space s) (19+pad s) w b=true ∧
    18<space s ∧ w.testBit 18=d ∧ (evolve w 4).testBit 18=(odd s ^^ d) :=
  by decide +revert +kernel

set_option maxHeartbeats 4000000 in
private theorem checked (s : State) (d e : Bool) :
    let c := cert s d e
    let r := patch s d e
    let u := Stride.parse c.2.1
    Stride.elapsed u=9 ∧
    Stride.checkSteps (evolve r 9) c.1 (space s) r u=true ∧
    Five.check (label (carry s d ^^ e)) rest c.2.2 c.1 (evolve r 9)=true :=
  by decide +revert +kernel

def Live (x y : Row) (s : State) (d : Bool) := Held x (Dense.load (codes d) y) s
def hole (x : Row) := run (frame x 1) 4
def flip (x : Row) (e : Bool) := if e then toggle (hole x) 3 else hole x
def exit (x : Row) (e : Bool) : Row := fun j => run (flip x e) 9 (j-6)
def resume (x : Row) (e : Bool) := frame (exit x e) 3

variable {x y : Row} {s : State} {d e : Bool}

theorem opened (h : Live x y s d) :
    Has (frame x 1) (-19) (19+pad s) (word s d) ∧
    LeftEq (frame (frame x 1) 1) (Dense.load rest y) := by
  have z := safe d
  rw [codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at z
  obtain ⟨k,l⟩ := Triple.ready h.data z.1 (y:=Dense.load (lit d::rest) y) h.base
  obtain ⟨f,g,_⟩ := opening s d
  have u := Stride.sound k g
  rw [f] at u
  have a : Has (frame x 1) 0 (pad s) (evolve (first s) 13) := by
    intro j hi
    rw [u j hi,frame]
    congr 1
    omega
  exact Triple.ready a z.2.1 l

theorem emitted (h : Live x y s d) :
    Has (hole x) (-15) (space s) (evolve (word s d) 4) := by
  obtain ⟨_,_,a,b,_⟩ := opening s d
  have r := Stride.sound (opened h).1 b
  rw [a] at r
  exact r

theorem wires (h : Live x y s d) : frame x 1 (-1)=d ∧ hole x 3=(odd s ^^ d) := by
  obtain ⟨_,_,_,_,r,t,b⟩ := opening s d
  exact ⟨((opened h).1 18 (by omega)).symm.trans t,(emitted h 18 r).symm.trans b⟩

private theorem west (x : Row) (t : Nat) (i : Int) (hi : i+t<3) :
    run (toggle x 3) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem shared (h : Live x y s d) (e : Bool) : LeftEq (exit x e) (Dense.load rest y) := by
  apply LeftEq.trans _ (opened h).2
  intro j hi
  rw [exit,frame,show 13*1=4+9 by rfl,run_add,show j-6*↑(1:Nat)=j-6 by omega]
  cases e
  · rfl
  exact west _ _ _ (by omega)

theorem issued (h : Live x y s d) (e : Bool) : Held (resume x e) y (label (carry s d ^^ e)) := by
  obtain ⟨_,_,_,_,b,_⟩ := opening s d
  have v : Has (flip x e) (-15) (space s) (patch s d e) := by
    cases e
    · simp [flip,patch,emitted h]
    exact changed (emitted h) 18
  obtain ⟨f,g,l⟩ := checked s d e
  have w := Stride.sound v g
  rw [f] at w
  have k : Has (exit x e) 0 (cert s d e).1 (evolve (patch s d e) 9) := by
    intro j hi
    rw [w j hi,exit]
    congr 1
    omega
  exact Five.run_all (qs:=rest) (ps:=(cert s d e).2.2) (s:=label (carry s d ^^ e))
    (by decide +kernel) (shared h e) k l

theorem ordinary (h : Live x y s d) : Held (frame x 5) y (label (carry s d)) := by
  have a := issued h false
  have z : exit x false=frame (frame x 1) 1 := by
    funext j
    rw [exit,frame,show 13*1=4+9 by rfl,run_add,show j-6*↑(1:Nat)=j-6 by omega]
    rfl
  rw [resume,z,←frame_add,←frame_add,Bool.xor_false] at a
  exact a

def gate (b : Bool) : Device where
  tape := codes b
  action s := label (carry s b)
  safe := safe b
  run := fun {_ _ _} h => ordinary (d:=b) h

end Rule30.Two.Feedback.Five.Add.Write
