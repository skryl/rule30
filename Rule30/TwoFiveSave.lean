import Rule30.TwoFiveAdd

/-!
Two packet gates preserve a full pair of live outputs. Both use a
literal with an editable second write followed by three clocks.
A finite boundary check covers the four western sites reachable
by the edit. Further west the ordinary cone bound suffices.
-/
namespace Rule30.Two.Feedback.Five.Save
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def pre (k : Bool) := if k then 251277 else 271450
def literal (k d : Bool) := if k then 144345+262144*(!d).toNat else 71852+262144*d.toNat
def rest := [140453,140453,140453]
def suffix (k d : Bool) := pre k::literal k d::rest
def codes (k d : Bool) := if k then 269965::suffix k d else suffix k d
def prepared (k : Bool) (s : State) :=
  if k then evolve (join 1 19 269965 (packet s)) 13 else packet s
def first (k : Bool) (s : State) := join 1 19 (pre k) (prepared k s)
def word (k : Bool) (s : State) (d : Bool) := join 1 19 (literal k d) (evolve (first k s) 13)
def patch (k : Bool) (s : State) (d e : Bool) := evolve (word k s d) 2 ^^^ (e.toNat <<< 18)
def answer (k : Bool) (s : State) (d : Bool) :=
  if k then decide (s=2 ∨ s=3) ^^ d else decide (s=0 ∨ s=1) ^^ d
def out (k : Bool) (s : State) (d e : Bool) : State :=
  if k then [3,3,1,1,0, 0,2,3,3,1, 0,2,0,0,1, 3,3,2,2,0][s.val+5*d.toNat+10*e.toNat]!
  else [3,4,2,2,0,2,0,3,3,4][s.val+5*(d ^^ e).toNat]!

def startWidth (k : Bool) (s : State) := [8,8,8,8,8,7,9,7,10,10][5*k.toNat+s.val]!
def startPlan (k : Bool) (s : State) := ["","","","","","13333","13333","13333","13333","31333"][5*k.toNat+s.val]!
def pad (k : Bool) (s : State) := [10,8,9,10,11,10,10,8,11,10][5*k.toNat+s.val]!
def plan (k : Bool) (s : State) := ["13333","13333","13333","13333","31333","33133","13333","13333","33331","33313"][5*k.toNat+s.val]!
private def cert (k : Bool) (s : State) (d e : Bool) : Nat × String × Dense.Steps :=
  [(7,"31133",[(6,"13333"),(9,"31333"),(8,"13333")]),
   (9,"31313",[(10,"31333"),(11,"13333"),(12,"13333")]),
   (9,"31313",[(10,"31333"),(11,"13333"),(12,"13333")]),
   (7,"31133",[(6,"13333"),(9,"31333"),(8,"13333")]),
   (8,"11333",[(12,"33133"),(12,"33133"),(11,"33331")]),
   (6,"31133",[(8,"33133"),(8,"13333"),(10,"31333")]),
   (6,"31133",[(8,"33133"),(8,"13333"),(10,"31333")]),
   (8,"11333",[(12,"33133"),(12,"33133"),(11,"33331")]),
   (10,"31133",[(11,"33313"),(10,"13333"),(12,"13333")]),
   (8,"33311",[(10,"13333"),(12,"13333"),(12,"33133")]),
   (8,"33311",[(10,"13333"),(12,"13333"),(12,"33133")]),
   (10,"31133",[(11,"33313"),(10,"13333"),(12,"13333")]),
   (9,"11333",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (10,"13331",[(10,"13333"),(12,"13333"),(12,"33133")]),
   (10,"13331",[(10,"13333"),(12,"13333"),(12,"33133")]),
   (9,"11333",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (9,"11333",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (9,"11333",[(12,"13333"),(12,"33133"),(11,"33331")]),
   (9,"11333",[(12,"13333"),(12,"33133"),(11,"33331")]),
   (9,"11333",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (10,"31133",[(10,"13333"),(10,"33133"),(8,"13333")]),
   (11,"31133",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (11,"31133",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (10,"31133",[(10,"13333"),(10,"33133"),(8,"13333")]),
   (10,"11333",[(10,"13333"),(10,"33133"),(8,"13333")]),
   (10,"13133",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (10,"13133",[(7,"13333"),(6,"31333"),(9,"31333")]),
   (10,"11333",[(10,"13333"),(10,"33133"),(8,"13333")]),
   (9,"13133",[(10,"13333"),(11,"33313"),(10,"13333")]),
   (7,"11333",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (8,"31331",[(7,"1131313"),(9,"13333"),(8,"13333")]),
   (8,"33113",[(10,"31333"),(10,"33313"),(12,"13333")]),
   (10,"13133",[(10,"13333"),(11,"33313"),(10,"13333")]),
   (9,"13331",[(8,"13333"),(8,"13333"),(10,"31333")]),
   (9,"13133",[(10,"13333"),(10,"33133"),(8,"13333")]),
   (8,"11333",[(10,"31333"),(10,"33313"),(12,"13333")]),
   (11,"13133",[(11,"13333"),(11,"33331"),(11,"33313")]),
   (9,"13133",[(10,"13333"),(11,"33313"),(10,"13333")]),
   (9,"13133",[(10,"13333"),(11,"33313"),(10,"13333")]),
   (11,"13133",[(11,"13333"),(11,"33331"),(11,"33313")])][20*k.toNat+4*s.val+2*d.toNat+e.toNat]!

theorem safe (k d : Bool) : (codes k d).all Dense.safe=true := by decide +revert +kernel

private theorem prep (s : State) :
    let a := Stride.parse (startPlan true s)
    Stride.elapsed a=13 ∧ Stride.checkSteps (prepared true s) (startWidth true s) 27
      (join 1 19 269965 (packet s)) a=true := by decide +revert +kernel

private theorem opening (k : Bool) (s : State) (d : Bool) :
    let a := Stride.parse (plan k s)
    let w := word k s d
    Stride.elapsed a=13 ∧
    Stride.checkSteps (evolve (first k s) 13) (pad k s) (19+startWidth k s) (first k s) a=true ∧
    8≤pad k s ∧ w.testBit 18=(d ^^ k) ∧ (evolve w 2).testBit 18=(answer k s d ^^ k) :=
  by decide +revert +kernel

private def edge (k : Bool) (s : State) (d : Bool) (r : Fin 16) := join 1 4 r.val (word k s d)

set_option maxHeartbeats 9000000 in
private theorem guard (k : Bool) (s : State) (d : Bool) (r : Fin 16) :
    let z := evolve (edge k s d r) 2
    agree 4 (evolve (z ^^^ (1 <<< 22)) 11) (evolve z 11)=true :=
  by decide +revert +kernel

set_option maxHeartbeats 8000000 in
private theorem checked (k : Bool) (s : State) (d e : Bool) :
    let c := cert k s d e
    let r := patch k s d e
    let u := Stride.parse c.2.1
    Stride.elapsed u=11 ∧
    Stride.checkSteps (evolve r 11) c.1 (15+pad k s) r u=true ∧
    Five.check (out k s d e) rest c.2.2 c.1 (evolve r 11)=true :=
  by decide +revert +kernel

def Live (x y : Row) (k : Bool) (s : State) (d : Bool) := Held x (Dense.load (codes k d) y) s
def stages (k : Bool) := k.toNat+1
def hole (x : Row) (k : Bool) := run (frame x (stages k)) 2
def flip (x : Row) (k e : Bool) := if e then toggle (hole x k) 1 else hole x k
def exit (x : Row) (k e : Bool) : Row := fun j => run (flip x k e) 11 (j-6)
def resume (x : Row) (k e : Bool) := frame (exit x k e) 3

variable {x y : Row} {s : State} {k d e : Bool}

private theorem advance {n a b m : Nat} {u : List Bool} (v : Has x (-19) n a)
    (r : Stride.elapsed u=13) (w : Stride.checkSteps b m n a u=true) :
    Has (frame x 1) 0 m b := by
  have z := Stride.sound v w
  rw [r] at z
  intro j hi
  rw [z j hi,frame]
  congr 1;omega

theorem start (h : Live x y k s d) :
    Has (frame x k.toNat) 0 (startWidth k s) (prepared k s) ∧
      LeftEq (frame x k.toNat) (Dense.load (suffix k d) y) := by
  cases k
  · have eq : startWidth false s=8 := (by decide +kernel : ∀ i, startWidth false i=8) s
    rw [eq,show false.toNat=0 by rfl,frame_zero]
    exact ⟨h.data,h.base⟩
  obtain ⟨a,b⟩ := Triple.ready h.data (q:=269965) (by decide +kernel)
    (y:=Dense.load (suffix true d) y) h.base
  exact ⟨advance a (prep s).1 (prep s).2,b⟩

theorem opened (h : Live x y k s d) :
    Has (frame x (stages k)) (-19) (19+pad k s) (word k s d) ∧
    LeftEq (frame (frame x (stages k)) 1) (Dense.load rest y) := by
  have z : (suffix k d).all Dense.safe=true := (by decide +kernel : ∀ i j, (suffix i j).all Dense.safe=true) k d
  rw [suffix,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at z
  obtain ⟨a,b⟩ := start h
  obtain ⟨v,l⟩ := Triple.ready a z.1 (y:=Dense.load (literal k d::rest) y) b
  obtain ⟨f,g,_⟩ := opening k s d
  rw [stages,frame_add]
  exact Triple.ready (advance v f g) z.2.1 l

theorem emitted (h : Live x y k s d) :
    Has (hole x k) (-17) (15+pad k s) (evolve (word k s d) 2) :=
  (opened h).1.after 2 (by omega)

theorem wires (h : Live x y k s d) :
    frame x (stages k) (-1)=(d ^^ k) ∧ hole x k 1=(answer k s d ^^ k) := by
  obtain ⟨_,_,r,t,b⟩ := opening k s d
  exact ⟨((opened h).1 18 (by omega)).symm.trans t,(emitted h 18 (by omega)).symm.trans b⟩

private theorem west (x : Row) (t : Nat) (i : Int) (hi : i+t<1) :
    run (toggle x 1) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem shared (h : Live x y k s d) (e : Bool) : LeftEq (exit x k e) (Dense.load rest y) := by
  obtain ⟨v,g⟩ := opened h
  apply LeftEq.trans _ g
  intro j hi
  rw [exit,frame,show 13*1=2+11 by rfl,run_add,show j-6*↑(1:Nat)=j-6 by omega]
  cases e
  · rfl
  by_cases lo : j< -4
  · exact west _ _ _ (by omega)
  let r : Fin 16 := ⟨pack (fun i => frame x (stages k) (-23+i)) 4,pack_lt _ _⟩
  have a : Has (frame x (stages k)) (-23) 4 r.val := fun i m => by simp [r,pack_bit,m]
  have room := (opening k s d).2.2.1
  have z : Has (hole x k) (-21) (19+pad k s) (evolve (edge k s d r) 2) :=
    (a.append v).after 2 (by omega)
  have p := changed z 22
  have f := (p.after (m:=4) 11 (by omega)).replace (Nat.le_refl 4) (guard k s d r)
  have c := z.after (m:=4) 11 (by omega)
  let i := (j+4).toNat
  have t := (f i (by unfold i;omega)).symm.trans (c i (by unfold i;omega))
  rw [show (-21:Int)+↑(11:Nat)+↑i=j-6 by unfold i;omega] at t
  exact t

theorem issued (h : Live x y k s d) (e : Bool) :
    Held (resume x k e) y (out k s d e) := by
  have v : Has (flip x k e) (-17) (15+pad k s) (patch k s d e) := by
    cases e
    · simp [flip,patch,emitted h]
    exact changed (emitted h) 18
  obtain ⟨f,g,l⟩ := checked k s d e
  have w := Stride.sound v g
  rw [f] at w
  have a : Has (exit x k e) 0 (cert k s d e).1 (evolve (patch k s d e) 11) := by
    intro j hi
    rw [w j hi,exit]
    congr 1;omega
  exact Five.run_all (qs:=rest) (ps:=(cert k s d e).2.2) (s:=out k s d e)
    (by decide +kernel) (shared h e) a l

theorem ordinary (h : Live x y k s d) :
    Held (frame x (codes k d).length) y (out k s d false) := by
  have a := issued h false
  have z : exit x k false=frame (frame x (stages k)) 1 := by
    funext j
    rw [exit,frame,show 13*1=2+11 by rfl,run_add,show j-6*↑(1:Nat)=j-6 by omega]
    rfl
  rw [resume,z,←frame_add,←frame_add] at a
  rw [show (codes k d).length=stages k+1+3 by cases k <;> rfl]
  exact a

def gate (k d : Bool) : Device where
  tape := codes k d
  action s := out k s d false
  safe := safe k d
  run := fun {_ _ _} h => ordinary (k:=k) (d:=d) h

end Rule30.Two.Feedback.Five.Save
