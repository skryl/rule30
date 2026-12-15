import Rule30.TwoRenewBinaryRead

/-!
An actual written bit with no incoming carry can be changed in place.
The new packet is exactly the packet for the opposite digit and the
full unread tape remains available. This holds in both directions.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def neutral (z : Bool) : Mode := if z then .blank else .done
def flip (x : Row) := toggle (run x 4) 1
def next (x : Row) : Row := fun i => run (flip x) 9 (i-6)
def resume (x : Row) : Row := fun i => run (flip x) 87 (i-42)

private def block (d z : Bool) := raw false d (label (neutral z))
private def edge (d z : Bool) (a : Fin 4) := join 1 2 a.val (evolve (block d z) 4)

private theorem safe_low (d z : Bool) (a : Fin 4) (i : Fin 2) :
    (evolve (edge d z a ^^^ (1 <<< 18)) 9).testBit i.val=
      (evolve (edge d z a) 9).testBit i.val := by decide +revert +kernel

private def patch (d z : Bool) (a : Fin 8) :=
  evolve (join 1 27 (block d z) a.val) 4 ^^^ (1 <<< 16)

private def width (d z : Bool) := (if z then 8 else 10)+d.toNat
private def key (d z : Bool) := Stride.parse (if z then if d then "11331" else "13113" else "333")

private def plan (d z : Bool) : Dense.Steps :=
  [[(7,"13333"),(9,"31333"),(10,"33313"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(10,"13333"),(12,"13333"),(10,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(8,"33313"),(9,"13333"),(10,"33313"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(9,"13333"),(10,"13333"),(7,"13333"),(6,"31333"),(9,"31333"),(8,"13333")]][2*z.toNat+d.toNat]!

set_option maxHeartbeats 20000000 in
private theorem checked (d z : Bool) (a : Fin 8) :
    Stride.checkSteps (evolve (patch d z a) 9) (width d z) 22 (patch d z a) (key d z)=true ∧
    Five.check (label (advance (!d) (neutral z))) (rest false) (plan d z) (width d z)
      (evolve (patch d z a) 9)=true := by decide +revert +kernel

variable {x y : Row} {d z : Bool}

private theorem left (x : Row) (t : Nat) (i : Int) (hi : i+t<1) :
    run (toggle x 1) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem shared (h : (gate false d).Live x y (label (neutral z))) :
    LeftEq (next x) (frame x 1) := by
  let a : Fin 4 := ⟨pack (fun j => run x 4 (-17+j)) 2,pack_lt _ _⟩
  have v : Has (run x 4) (-17) 2 a.val := fun j lt => by simp [a,pack_bit,lt]
  have g : Has (run x 4) (-17) 20 (edge d z a) :=
    v.append ((word h).after (m:=18) 4 (by decide))
  have e := changed g 18
  rw [show (-17:Int)+↑(18:Nat)=1 by decide] at e
  intro i hi
  rw [next,flip,frame,show 13*1=4+9 by decide,Rule30.run_add,
    show i-6*↑(1:Nat)=i-6 by omega]
  by_cases lo : i< -2
  · exact left _ _ _ (by omega)
  let k : Fin 2 := ⟨(i+2).toNat,by omega⟩
  have eq := safe_low d z a k
  rw [e.after (m:=2) 9 (by decide) k.val k.isLt,g.after (m:=2) 9 (by decide) k.val k.isLt,
    show (-17:Int)+↑(9:Nat)+↑k.val=i-6 by dsimp [k];omega] at eq
  exact eq

private theorem loaded (h : (gate false d).Live x y (label (neutral z))) :
    LeftEq (next x) (Dense.load (rest false) y) := by
  apply LeftEq.trans (shared h)
  have v := (readied (valid false d) (y:=Dense.load (rest false) y) h.base).2
  intro i hi
  have e := v i hi
  change run x 13 (i+13-19)=_ at e
  rwa [show i+13-19=i-6 by omega] at e

theorem flip_gate (h : (gate false d).Live x y (label (neutral z))) :
    Held (resume x) y (label (advance (!d) (neutral z))) := by
  let a : Fin 8 := ⟨pack (fun i => x (8+i)) 3,pack_lt _ _⟩
  have v : Has x (-19+↑(27:Nat)) 3 a.val := by
    intro j hj
    simp [a,pack_bit,hj]
  have f := changed (((word h).append v).after (m:=22) 4 (by decide)) 16
  rw [show (-19:Int)+↑(4:Nat)+↑(16:Nat)=1 by decide] at f
  have data : Has (Binary.flip x) (-15) 22 (patch d z a) := f
  obtain ⟨ok,c⟩ := checked d z a
  have u := Stride.sound data ok
  rw [show Stride.elapsed (key d z)=9 by cases d <;> cases z <;> rfl] at u
  have k : Has (next x) 0 (width d z) (evolve (patch d z a) 9) := by
    intro j lt
    rw [u _ lt,next]
    congr 1;omega
  have r := Five.run_all (qs:=rest false) (ps:=plan d z)
    (s:=label (advance (!d) (neutral z))) (by decide +kernel) (loaded h) k c
  have e : frame (next x) (rest false).length=resume x := by
    funext j
    unfold next
    rw [frame,translate,←Rule30.run_add,resume,show (rest false).length=6 by rfl,
      show j-6*↑(6:Nat)-6=j-42 by omega]
  rw [e] at r
  exact r

end Rule30.Two.Renewal.Binary
