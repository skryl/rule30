import Rule30.TwoFivePickScan

/-!
One-site intervention in a freshly written zero-digit result. On a
selected digit this complements the outgoing borrow. On an unselected
digit it changes banks and starts a borrow. Both cases preserve the
entire lower continuation.
-/
namespace Rule30.Two.Feedback.Five.Pick
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def flip (x : Row) := toggle (run x 4) 1
def exit (x : Row) : Row := fun i => run (flip x) 9 (i-6)
def resume (x : Row) : Row := fun i => run (flip x) 48 (i-24)

private def edge (q b : Bool) (a : Fin 4) :=
  join 1 2 a.val (evolve (raw false q b) 4)

private theorem safe_low (q b : Bool) (a : Fin 4) (i : Fin 2) :
    (evolve (edge q b a ^^^ (1 <<< 18)) 9).testBit i.val=
      (evolve (edge q b a) 9).testBit i.val := by decide +revert +kernel

private def patch (q b : Bool) := evolve (raw false q b) 4 ^^^ (1 <<< 16)
private def width (q b : Bool) := if q && b then 7 else 6
private def plan (q b : Bool) : Dense.Steps :=
  if q && b then [(8,"13333"),(8,"33313"),(10,"31333")]
  else [(6,"13333"),(8,"31333"),(10,"33313")]

private def final := [140453,145803,140453]

private theorem checked (q b : Bool) :
    Stride.checkSteps (evolve (patch q b) 9) (width q b) 19 (patch q b)
      (Stride.parse "333")=true ∧
    Five.check (label false (!(q && b))) final (plan q b) (width q b)
      (evolve (patch q b) 9)=true := by decide +revert +kernel

variable {x y : Row} {q b : Bool}

private theorem word (h : (gate false).Live x y (label q b)) :
    Has x (-19) 27 (raw false q b) := by
  have r := safe false
  rw [codes,List.all_cons,Bool.and_eq_true] at r
  have l : Has x (-19) 19 (code false) :=
    (readied (Dense.shielded r.1) (y:=Dense.load final y) h.base).1
  exact l.append h.data

private theorem left (x : Row) (t : Nat) (i : Int) (hi : i+t<1) :
    run (toggle x 1) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem shared (h : (gate false).Live x y (label q b)) :
    LeftEq (exit x) (frame x 1) := by
  let a : Fin 4 := ⟨pack (fun j => run x 4 (-17+j)) 2,pack_lt _ _⟩
  have v : Has (run x 4) (-17) 2 a.val := fun j lt => by simp [a,pack_bit,lt]
  have d : Has (run x 4) (-17) 20 (edge q b a) :=
    v.append ((word h).after (m:=18) 4 (by decide))
  have r := changed d 18
  rw [show (-17:Int)+↑(18:Nat)=1 by decide] at r
  intro i hi
  rw [exit,flip,frame,show 13*1=4+9 by decide,Rule30.run_add,
    show i-6*↑(1:Nat)=i-6 by omega]
  by_cases lo : i< -2
  · exact left _ _ _ (by omega)
  let k : Fin 2 := ⟨(i+2).toNat,by omega⟩
  have eq := safe_low q b a k
  rw [r.after (m:=2) 9 (by decide) k.val k.isLt,d.after (m:=2) 9 (by decide) k.val k.isLt,
    show (-17:Int)+↑(9:Nat)+↑k.val=i-6 by dsimp [k];omega] at eq
  exact eq

private theorem loaded (h : (gate false).Live x y (label q b)) :
    LeftEq (exit x) (Dense.load final y) := by
  apply LeftEq.trans (shared h)
  have r := safe false
  rw [codes,List.all_cons,Bool.and_eq_true] at r
  have v := (readied (Dense.shielded r.1)
    (y:=Dense.load final y) h.base).2
  intro i hi
  have e := v i hi
  change run x 13 (i+13-19)=_ at e
  rwa [show i+13-19=i-6 by omega] at e

theorem flip_gate (h : (gate false).Live x y (label q b)) :
    Held (resume x) y (label false (!(q && b))) := by
  have f := changed ((word h).after (m:=19) 4 (by decide)) 16
  rw [show (-19:Int)+↑(4:Nat)+↑(16:Nat)=1 by decide] at f
  have data : Has (Pick.flip x) (-15) 19 (patch q b) := f
  obtain ⟨ok,c⟩ := checked q b
  have u := Stride.sound data ok
  rw [show Stride.elapsed (Stride.parse "333")=9 by rfl] at u
  have d : Has (exit x) 0 (width q b) (evolve (patch q b) 9) := by
    intro j lt
    rw [u _ lt,exit]
    congr 1;omega
  have r := Five.run_all (qs:=final) (ps:=plan q b) (s:=label false (!(q && b)))
    (by decide +kernel) (loaded h) d c
  have e : frame (exit x) final.length=resume x := by
    funext j
    unfold exit
    rw [frame,translate,←Rule30.run_add,resume,show final.length=3 by rfl,
      show j-6*↑(3:Nat)-6=j-24 by omega]
  rw [e] at r
  exact r

def remaining (r : Bool) := 4*r.toNat

theorem Active.flip {d : Digit} {w : Word} {r : Bool}
    (h : Active x y (d::w) q b) (hd : bit d r=false) :
    Active (frame (resume (bank x r)) (remaining r)) y w r (!(spend r q b)) := by
  obtain ⟨l,j⟩ := Device.Live.split (d:=gate d.1) (e:=gate d.2) h.first
  rw [action] at j
  cases r
  · change d.2=false at hd
    rw [hd] at j
    have v := flip_gate j
    have e : spend false q b=((!q) && chain d.1 q b) := by
      cases q <;> cases b <;> simp [spend,chain]
    rw [e,show remaining false=0 by rfl,frame_zero]
    exact v
  change d.1=false at hd
  rw [hd] at l
  have v := (gate d.2).run (flip_gate l)
  rw [action,show chain d.2 false (!(q && b))=(!(q && b)) by simp [chain]] at v
  rw [show spend true q b=(q && b) by cases q <;> rfl]
  exact v

end Rule30.Two.Feedback.Five.Pick
