import Rule30.TwoFiveTandemScan

/-!
Two distinct intervention sites on a zero first result. Changing
the first write suppresses the second borrow. Changing the second
write complements that borrow. Both cases preserve the first borrow
and the entire remaining tape.
-/
namespace Rule30.Two.Feedback.Five.Tandem
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def flip (x : Row) (first : Bool) :=
  if first then run (toggle (run x 3) 2) 1 else toggle (run x 4) 3
def exit (x : Row) (first : Bool) : Row := fun i => run (flip x first) 9 (i-6)
def resume (x : Row) (first : Bool) : Row := fun i => run (flip x first) 61 (i-30)
def result (first c : Bool) := !(first || c)

private def edge (d c : Bool) (a : Fin 4) :=
  join 1 2 a.val (evolve (raw d d c) 3)

private theorem safe_low (d c : Bool) (a : Fin 4) (i : Fin 2) :
    (evolve (edge d c a ^^^ (1 <<< 20)) 10).testBit i.val=
      (evolve (edge d c a) 10).testBit i.val := by decide +revert +kernel

private def patch (first d c : Bool) (i : Fin 4) :=
  let w := evolve (join 1 27 (raw d d c) i.val) 3
  if first then evolve (w ^^^ (1 <<< 18)) 1 else evolve w 1 ^^^ (1 <<< 18)
private def index (first d c : Bool) := 4*first.toNat+2*d.toNat+c.toNat
private def width (first d c : Bool) := [8,8,9,7,7,9,8,7][index first d c]!
private def plan (first d c : Bool) : Dense.Steps :=
  [[(8,"33133"),(8,"13333"),(11,"31333"),(12,"31333")],
   [(9,"13333"),(10,"13333"),(7,"13333"),(8,"13333")],
   [(8,"13333"),(8,"13333"),(11,"31333"),(12,"31333")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(8,"33133")],
   [(9,"31333"),(10,"13333"),(7,"13333"),(8,"13333")],
   [(9,"13333"),(10,"13333"),(7,"13333"),(8,"13333")],
   [(7,"13333"),(8,"13333"),(8,"13333"),(8,"33133")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(8,"33133")]][index first d c]!

set_option maxHeartbeats 5000000 in
private theorem checked (first d c : Bool) (i : Fin 4) :
    Stride.checkSteps (evolve (patch first d c i) 9) (width first d c) 21
      (patch first d c i) (Stride.parse "333")=true ∧
    Five.check (label false (result first c)) final (plan first d c) (width first d c)
      (evolve (patch first d c i) 9)=true := by decide +revert +kernel

variable {x y : Row} {d b c first : Bool} {w : List Bool}

private theorem left (x : Row) (a : Int) (t : Nat) (i : Int) (hi : i+t<a) :
    run (toggle x a) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem shared (h : (gate d).Live x y (label d c)) :
    LeftEq (exit x first) (frame x 1) := by
  intro i hi
  rw [exit,flip,frame,show 13*1=4+9 by decide,Rule30.run_add,
    show i-6*↑(1:Nat)=i-6 by omega]
  cases first
  · exact left _ _ _ _ (by omega)
  rw [if_pos rfl,←Rule30.run_add,show 4=3+1 by decide,Rule30.run_add,←Rule30.run_add]
  by_cases lo : i< -2
  · exact left _ _ _ _ (by omega)
  let a : Fin 4 := ⟨pack (fun j => run x 3 (-18+j)) 2,pack_lt _ _⟩
  have v : Has (run x 3) (-18) 2 a.val := fun j lt => by simp [a,pack_bit,lt]
  have z : Has (run x 3) (-18) 22 (edge d c a) :=
    v.append ((word h).after (m:=20) 3 (by decide))
  have r := changed z 20
  rw [show (-18:Int)+↑(20:Nat)=2 by decide] at r
  let k : Fin 2 := ⟨(i+2).toNat,by omega⟩
  have eq := safe_low d c a k
  rw [r.after (m:=2) 10 (by decide) k.val k.isLt,z.after (m:=2) 10 (by decide) k.val k.isLt,
    show (-18:Int)+↑(10:Nat)+↑k.val=i-6 by dsimp [k];omega] at eq
  exact eq

private theorem loaded (h : (gate d).Live x y (label d c)) :
    LeftEq (exit x first) (Dense.load final y) := by
  apply LeftEq.trans (shared h)
  have v := (readied (valid d) (y:=Dense.load final y) h.base).2
  intro i hi
  have e := v i hi
  change run x 13 (i+13-19)=_ at e
  rwa [show i+13-19=i-6 by omega] at e

theorem flip_gate (h : (gate d).Live x y (label d c)) (first : Bool) :
    Held (resume x first) y (label false (result first c)) := by
  let i : Fin 4 := ⟨pack (fun j => x (8+j)) 2,pack_lt _ _⟩
  have extra : Has x (-19+↑(27:Nat)) 2 i.val := by
    intro j lt
    simp [i,pack_bit,lt]
  have f := ((word h).append extra).after (m:=23) 3 (by decide)
  have data : Has (flip x first) (-15) 21 (patch first d c i) := by
    cases first
    · have g := changed (f.after (m:=21) 1 (by decide)) 18
      rw [show (-19:Int)+↑(3:Nat)+↑(1:Nat)+↑(18:Nat)=3 by decide,←Rule30.run_add] at g
      exact g
    have g := changed f 18
    rw [show (-19:Int)+↑(3:Nat)+↑(18:Nat)=2 by decide] at g
    exact g.after (m:=21) 1 (by decide)
  obtain ⟨ok,a⟩ := checked first d c i
  have u := Stride.sound data ok
  rw [show Stride.elapsed (Stride.parse "333")=9 by rfl] at u
  have z : Has (exit x first) 0 (width first d c) (evolve (patch first d c i) 9) := by
    intro j lt
    rw [u _ lt,exit]
    congr 1;omega
  have r := Five.run_all (qs:=final) (ps:=plan first d c) (s:=label false (result first c))
    (by decide +kernel) (loaded h) z a
  have e : frame (exit x first) final.length=resume x first := by
    funext j
    unfold exit
    rw [frame,translate,←Rule30.run_add,resume,show final.length=4 by rfl,
      show j-6*↑(4:Nat)-6=j-30 by omega]
  rw [e] at r
  exact r

theorem Active.flip (h : Active x y (d::w) b c) (z : run x 3 2=false) (first : Bool) :
    Tandem.flip x first 3=(!c) ∧ Active (resume x first) y w false (result first c) := by
  obtain ⟨_,j,e,f,t⟩ := digit h.first
  have eq : b=d := by cases b <;> cases d <;> simp_all
  subst b
  refine ⟨?_,flip_gate h.first first⟩
  cases first
  · rw [Tandem.flip,if_neg (by decide : ¬false=true),toggle,if_pos rfl,t,z,Bool.false_xor]
  change (toggle (run x 3) 2 2 ^^ (toggle (run x 3) 2 3 || toggle (run x 3) 2 4))=_
  simp [toggle,z,e,f]

end Rule30.Two.Feedback.Five.Tandem
