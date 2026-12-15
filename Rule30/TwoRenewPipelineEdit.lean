import Rule30.TwoRenewPipelineScan

/-!
Toggle exactly the left input to the second arithmetic step.
The entire unread tape is preserved in every incoming mode.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode advance active)
open Feedback.Five Feedback Recurrent Control Packet Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def change (d : Bool) (m : Mode) := if m=.dec then advance d m else advance (!d) m
def flip (x : Row) := toggle (run x 3) 2
def cut (x : Row) := run (flip x) 1
def next (x : Row) : Row := fun i => run (flip x) 10 (i-6)
def resume (x : Row) : Row := fun i => run (flip x) 101 (i-48)

theorem spill_change (d : Bool) (m : Mode) :
    spill (change d m)=(spill m && (d ^^ active m)) := by
  cases m <;> decide +revert +kernel

private def block (d : Bool) (m : Mode) := raw false d (label m)
private def edge (d : Bool) (m : Mode) (a : Fin 4) :=
  join 1 2 a.val (evolve (block d m) 3)

private theorem safe_low (d : Bool) (m : Mode) (a : Fin 4) (i : Fin 2) :
    (evolve (edge d m a ^^^ (1 <<< 20)) 10).testBit i.val=
      (evolve (edge d m a) 10).testBit i.val := by
  cases m <;> decide +revert +kernel

private def patch (d : Bool) (m : Mode) (a : Fin 8) :=
  evolve (evolve (join 1 27 (block d m) a.val) 3 ^^^ (1 <<< 18)) 1

private def index (d : Bool) : Mode → Nat
  | .inc => d.toNat
  | .dec => 2+d.toNat
  | .blank => 4+d.toNat
  | .done => 6+d.toNat
private def width (d : Bool) (m : Mode) := [10,10,8,9,11,10,8,8][index d m]!
private def key (d : Bool) (m : Mode) :=
  Stride.parse (if index d m=7 then "11313" else "333")

private def plan (d : Bool) (m : Mode) : Dense.Steps :=
  [[(8,"31333"),(8,"13333"),(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313"),(12,"13333")],
   [(9,"13333"),(11,"13333"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(10,"13333"),(11,"31333"),(13,"33313"),(13,"31333"),(15,"33313"),(18,"31333"),(19,"13333")],
   [(7,"13333"),(10,"33331"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(13,"13333"),(15,"31333"),(15,"13333"),(16,"13333"),(15,"13333"),(15,"13333"),(12,"13333")],
   [(10,"13333"),(8,"13333"),(10,"33133"),(11,"13333"),(12,"13333"),(12,"33133"),(11,"33331")],
   [(8,"33133"),(11,"33133"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(7,"13333"),(10,"33331"),(12,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(12,"33133")]][index d m]!

set_option maxHeartbeats 24000000 in
private theorem checked (d : Bool) (m : Mode) (a : Fin 8) :
    Stride.checkSteps (evolve (patch d m a) 9) (width d m) 22 (patch d m a) (key d m)=true ∧
    Five.check (label (change d m)) (rest false) (plan d m) (width d m)
      (evolve (patch d m a) 9)=true := by
  cases m <;> decide +revert +kernel

variable {x y : Row} {d : Bool} {m : Mode}

private theorem left (x : Row) (t : Nat) (i : Int) (hi : i+t<2) :
    run (toggle x 2) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem shared (h : (gate false d).Live x y (label m)) :
    LeftEq (next x) (frame x 1) := by
  let a : Fin 4 := ⟨pack (fun j => run x 3 (-18+j)) 2,pack_lt _ _⟩
  have v : Has (run x 3) (-18) 2 a.val := fun j lt => by simp [a,pack_bit,lt]
  have g : Has (run x 3) (-18) 22 (edge d m a) :=
    v.append ((word h).after (m:=20) 3 (by decide))
  have e := changed g 20
  rw [show (-18:Int)+↑(20:Nat)=2 by decide] at e
  intro i hi
  rw [next,flip,frame,show 13*1=3+10 by decide,Rule30.run_add,
    show i-6*↑(1:Nat)=i-6 by omega]
  by_cases lo : i< -2
  · exact left _ _ _ (by omega)
  let k : Fin 2 := ⟨(i+2).toNat,by omega⟩
  have eq := safe_low d m a k
  rw [e.after (m:=2) 10 (by decide) k.val k.isLt,g.after (m:=2) 10 (by decide) k.val k.isLt,
    show (-18:Int)+↑(10:Nat)+↑k.val=i-6 by dsimp [k];omega] at eq
  exact eq

private theorem loaded (h : (gate false d).Live x y (label m)) :
    LeftEq (next x) (Dense.load (rest false) y) := by
  apply LeftEq.trans (shared h)
  have v := (readied (valid false d) (y:=Dense.load (rest false) y) h.base).2
  intro i hi
  have e := v i hi
  change run x 13 (i+13-19)=_ at e
  rwa [show i+13-19=i-6 by omega] at e

theorem flip_gate (h : (gate false d).Live x y (label m)) :
    Held (resume x) y (label (change d m)) := by
  let a : Fin 8 := ⟨pack (fun i => x (8+i)) 3,pack_lt _ _⟩
  have v : Has x (-19+↑(27:Nat)) 3 a.val := by intro j hj;simp [a,pack_bit,hj]
  have f := changed (((word h).append v).after (m:=24) 3 (by decide)) 18
  rw [show (-19:Int)+↑(3:Nat)+↑(18:Nat)=2 by decide] at f
  have data : Has (cut x) (-15) 22 (patch d m a) := f.after (m:=22) 1 (by decide)
  obtain ⟨ok,c⟩ := checked d m a
  have u := Stride.sound data ok
  rw [show Stride.elapsed (key d m)=9 by cases m <;> cases d <;> rfl] at u
  have k : Has (next x) 0 (width d m) (evolve (patch d m a) 9) := by
    intro j lt
    rw [u _ lt,next,cut,←run_add]
    congr 1;omega
  have r := Five.run_all (qs:=rest false) (ps:=plan d m)
    (s:=label (change d m)) (by decide +kernel) (loaded h) k c
  have e : frame (next x) (rest false).length=resume x := by
    funext j
    unfold next
    rw [frame,translate,←Rule30.run_add,resume,show (rest false).length=7 by rfl,
      show j-6*↑(7:Nat)-6=j-48 by omega]
  rw [e] at r
  exact r

end Rule30.Two.Renewal.Pipeline
