import Rule30.TwoFiveFourthDigit
import Rule30.TwoFiveTripleEdit

/-!
An outstanding fourth debit on a zero digit. Complement any of
its four consecutive writes and resume ordinary evolution. The
entire lower continuation survives at the same time, while the
new packet changes the next borrow request.
-/
namespace Rule30.Two.Feedback.Five.Fourth.Edit
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

abbrev Index := Fin 4
def age (i : Index) := 3+i.val
def pos (i : Index) : Int := 2+↑i.val
def hole (x : Row) (i : Index) := run (frame x 2) (age i)
def flip (x : Row) (i : Index) := toggle (hole x i) (pos i)
def exit (x : Row) (i : Index) : Row := fun j => run (flip x i) (13-age i) (j-6)
def resume (x : Row) (i : Index) := frame (exit x i) 2
def returned (i : Index) : State := if i=0 then 3 else 4
def out (i : Index) : State := if i=0 then 4 else 1
def core := word 2 4 false
def edge (r : Fin 16) := join 1 4 r.val core

variable {x y : Row} {i : Index}

private theorem guard (i : Index) (r : Fin 16) :
    let z := evolve (edge r) (age i)
    agree 4 (evolve (z ^^^ (1 <<< 22)) (13-age i))
      (evolve z (13-age i))=true := by decide +revert +kernel

private theorem west (x : Row) (a : Int) (t : Nat) (j : Int) (hi : j+t<a) :
    run (toggle x a) t j=run x t j := by
  induction t generalizing j with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem shared (h : (raw 2 false).Live x y 4) :
    LeftEq (exit x i) (Dense.load [140453,140453] y) := by
  obtain ⟨e,g⟩ := supplied h
  change Has (frame x 2) (-19) 29 core at e
  apply LeftEq.trans _ g
  intro j hi
  have t : age i≤6 := by unfold age;omega
  rw [exit,frame,show 13*1=age i+(13-age i) by omega,Rule30.run_add,
    show j-6*↑(1:Nat)=j-6 by omega]
  by_cases lo : j< -4
  · exact west _ _ _ _ (by unfold pos age;omega)
  let r : Fin 16 := ⟨pack (fun k => frame x 2 (-23+k)) 4,pack_lt _ _⟩
  have a : Has (frame x 2) (-23) 4 r.val := fun k h => by simp [r,pack_bit,h]
  have z : Has (hole x i) (-23+↑(age i)) (33-2*age i) (evolve (edge r) (age i)) :=
    (a.append e).after (age i) (by omega)
  have v := changed z 22
  rw [show (-23:Int)+↑(age i)+↑(22:Nat)=pos i by unfold age pos;omega] at v
  have d := (v.after (m:=4) (13-age i) (by omega)).replace (Nat.le_refl 4) (guard i r)
  have b := z.after (m:=4) (13-age i) (by omega)
  let k := (j+4).toNat
  have E := (d k (by unfold k;omega)).symm.trans (b k (by unfold k;omega))
  rw [show (-23:Int)+↑(age i)+↑(13-age i:Nat)+↑k=j-6 by unfold k;omega] at E
  exact E

private def patch (i : Index) := evolve core (age i) ^^^ (1 <<< 18)
private def width (i : Index) := [23,21,19,19][i.val]!
private def cert (i : Index) : Nat × String × Dense.Steps :=
  [(10,"3133",[(8,"13333"),(8,"13333")]),
   (7,"333",[(8,"13333"),(8,"13333")]),
   (7,"3113",[(8,"13333"),(8,"13333")]),
   (7,"133",[(8,"13333"),(8,"13333")])][i.val]!

private theorem checked (i : Index) :
    let r := cert i
    let u := patch i
    let t := 13-age i
    let v := Stride.parse ["3","13","131","33"][i.val]!
    Stride.elapsed v=age i ∧ Stride.checkSteps (evolve core (age i)) (width i) 29 core v=true ∧
    Stride.elapsed (Stride.parse r.2.1)=t ∧
    Stride.checkSteps (evolve u t) r.1 (width i) u (Stride.parse r.2.1)=true ∧
    Five.check (returned i) [140453,140453] r.2.2 r.1 (evolve u t)=true :=
  by decide +revert +kernel

theorem decoded (i : Index) : decode 2 (returned i)=out i := by decide +revert +kernel

theorem edited (h : (raw 2 false).Live x y 4) (i : Index) :
    Held (resume x i) y (returned i) := by
  have a : Has (frame x 2) (-19) 29 core := opened h
  obtain ⟨s,b,l,e,k⟩ := checked i
  have z := Stride.sound a b
  rw [s] at z
  have v := changed z 18
  rw [show (-19:Int)+↑(age i)+↑(18:Nat)=pos i by unfold age pos;omega] at v
  have u : Has (flip x i) (-19+↑(age i)) (width i) (patch i) := v
  have w := Stride.sound u e
  rw [l] at w
  have t : age i≤6 := by unfold age;omega
  have c : Has (exit x i) 0 (cert i).1 (evolve (patch i) (13-age i)) := by
    intro m hm
    rw [w m hm,exit]
    congr 1;omega
  exact Five.run_all (qs:=[140453,140453]) (ps:=(cert i).2.2) (s:=returned i)
    (by decide +kernel) (shared h) c k

end Rule30.Two.Feedback.Five.Fourth.Edit
