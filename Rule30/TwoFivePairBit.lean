import Rule30.TwoFivePairBorrow

/-!
Changing the freshly written difference of a zero digit flips the
outgoing borrow and preserves both the label and the complete suffix.
The edited bit is measured four ticks after the input has arrived.
-/
namespace Rule30.Two.Feedback.Five.PairLatch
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

private def patch (q b : Bool) (i : Fin 8) :=
  evolve (join 1 27 (raw false q b) i.val) 4 ^^^ (1 <<< 16)
private def first (q b : Bool) := Stride.parse (if b && !q then "11313" else "333")
private def width (q b : Bool) := if b then (if q then 11 else 8) else (if q then 10 else 9)
private def plan (q b : Bool) : Dense.Steps :=
  [[(10,"33313"),(12,"13333"),(12,"33133")],
   [(13,"31333"),(11,"13333"),(11,"33331")],
   [(8,"13333"),(10,"31333"),(10,"33313")],
   [(8,"13333"),(10,"33313"),(12,"13333")]][2*b.toNat+q.toNat]!

private def final := [140453,140453,140453]

set_option maxHeartbeats 5000000 in
private theorem checked (q b : Bool) (i : Fin 8) :
    Stride.elapsed (first q b)=9 ∧
    Stride.checkSteps (evolve (patch q b i) 9) (width q b) 22 (patch q b i)
      (first q b)=true ∧
    Five.check (label q (!b)) final (plan q b) (width q b) (evolve (patch q b i) 9)=true := by
  decide +revert +kernel

variable {x y : Row} {q b : Bool} {w : List Bool}

private theorem left (x : Row) (t : Nat) (i : Int) (hi : i+t<1) :
    run (toggle x 1) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,toggle,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem shared (h : Active x y (false::w) q b) :
    LeftEq (exit x) (frame x 1) := by
  let a : Fin 4 := ⟨pack (fun j => run x 4 (-17+j)) 2,pack_lt _ _⟩
  have v : Has (run x 4) (-17) 2 a.val := fun j lt => by simp [a,pack_bit,lt]
  have d : Has (run x 4) (-17) 20 (edge q b a) :=
    v.append (h.word.after (m:=18) 4 (by decide))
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

private theorem loaded (h : Active x y (false::w) q b) :
    LeftEq (exit x) (Dense.load final (Dense.load (serial w).tape y)) := by
  apply LeftEq.trans (shared h)
  have r := safe false
  rw [codes,List.all_cons,Bool.and_eq_true] at r
  have v := (readied (Dense.shielded r.1)
    (y:=Dense.load final (Dense.load (serial w).tape y)) h.first.base).2
  intro i hi
  have e := v i hi
  change run x 13 (i+13-19)=_ at e
  rwa [show i+13-19=i-6 by omega] at e

theorem Active.flip (h : Active x y (false::w) q b) :
    Active (resume x) y w q (!b) := by
  let i : Fin 8 := ⟨pack (fun j => x (8+j)) 3,pack_lt _ _⟩
  have extra : Has x (-19+↑(27:Nat)) 3 i.val := by
    intro j lt
    simp [i,pack_bit,lt]
  have f := changed ((h.word.append extra).after (m:=22) 4 (by decide)) 16
  rw [show (-19:Int)+↑(4:Nat)+↑(16:Nat)=1 by decide] at f
  have data : Has (PairLatch.flip x) (-15) 22 (patch q b i) := f
  obtain ⟨eq,ok,c⟩ := checked q b i
  have u := Stride.sound data ok
  rw [eq] at u
  have d : Has (exit x) 0 (width q b) (evolve (patch q b i) 9) := by
    intro j lt
    rw [u _ lt,exit]
    congr 1;omega
  have r := Five.run_all (qs:=final) (ps:=plan q b) (s:=label q (!b))
    (by decide +kernel) (loaded h) d c
  have e : frame (exit x) final.length=resume x := by
    funext j
    unfold exit
    rw [frame,translate,←Rule30.run_add,resume,show final.length=3 by rfl,
      show j-6*↑(3:Nat)-6=j-24 by omega]
  rw [e] at r
  exact r

end Rule30.Two.Feedback.Five.PairLatch
