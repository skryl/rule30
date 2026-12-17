import Rule30.ClockLimitDelay

/-!
The delayed count decides an actual future report. For any split
after a nonempty prefix whose count is above the desired value,
replace one generated one by zero. At a threshold separating those
counts the unedited run never signals. The continuation from the
edited row does, after reading the entire remaining input.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open Ruler (frame)
open ClockAlarm (shift translate)
open Quad.Glider.Courier (Below)

theorem reset_count (u v : List Bool) (b : Bool) (i : Nat)
    (low : i<u.count true+b.toNat) :
    let k := i+v.count true
    let w := u++b::v
    let p := cut v (copies w.length k)
    let t := waitingTime u i
    let y := frame (raw w k) t
    let goal := stop w.length k
    t<goal ∧ y (p+178)=true ∧
      Weave.pulse (frame (toggle y (p+178)) (goal-t)) 0 false := by
  let k := i+v.count true
  let w := u++b::v
  let n := copies w.length k
  let t := waitingTime u i
  let y := frame (raw w k) t
  let p := cut v n
  let a := program (text v)++train n
  obtain ⟨spot,h⟩ := control u v b k i low
  have z := h.arrive
  have tm := timing_score (text v) true
  have f := timing (program (text v)) n tm.1
  have g := f.1
  rw [tm.2,script_score,(shapes v (v.count true)).1,Weave.duration] at g
  rw [show Weave.wait true=725 by decide] at g
  have len : w.length=u.length+1+v.length := by
    unfold w; rw [List.length_append,List.length_cons];omega
  have time : stop w.length k=t+130+Weave.time a true := by
    change date (ticks w.length k) n=_
    unfold date t waitingTime arrival a
    unfold ticks at g ⊢
    unfold k at *
    omega
  have pos : p-↑(Weave.width a)=0 := by
    unfold p cut a
    rw [Weave.width_add,(counts _).1,(properties v).1]
    omega
  change Weave.pulse (frame (frame (toggle y (p+178)) 130) (Weave.time a true))
    (p-↑(Weave.width a)) (Weave.state a true) at z
  rw [pos,show Weave.state a true=false from f.2,←Ruler.add] at z
  change t<stop w.length k ∧ _ ∧ Weave.pulse _ _ _
  rw [show stop w.length k-t=130+Weave.time a true by omega]
  exact ⟨by omega,spot,z⟩

theorem ordinary (w : List Bool) (k t : Nat) :
    run (encode w k) t =
      shift (frame (raw w k) t) (↑(stop w.length k)-↑t) := by
  have f : encode w k=shift (raw w k) ↑(stop w.length k) := by
    rw [←compiled,←(shapes w k).2.2.1]
    rfl
  funext j
  rw [f,translate,shift,frame,
    show j+(↑(stop w.length k)-↑t)+↑t=j+(↑(stop w.length k):Int) by omega]

theorem move (y : Row) (j s : Int) :
    toggle (shift y s) (j-s) = shift (toggle y j) s := by
  funext r
  simp only [toggle,shift,show j-s=r ↔ j=r+s by omega]

theorem effect (u v : List Bool) (b : Bool) (i : Nat)
    (low : i<u.count true+b.toNat) :
    let k := i+v.count true
    let w := u++b::v
    let p := cut v (copies w.length k)
    let t := waitingTime u i
    let x := encode w k
    let j := p+178-(↑(stop w.length k)-↑t)
    ¬Rings x ∧ t<stop w.length k ∧ run x t j=true ∧
      Mark (run (toggle (run x t) j) (stop w.length k-t)) 0 := by
  let k := i+v.count true
  let w := u++b::v
  let t := waitingTime u i
  let p := cut v (copies w.length k)
  let d := stop w.length k-t
  have big : k<w.count true := by
    unfold k w
    rw [List.count_append,List.count_cons]
    cases b <;> simp_all <;> omega
  have no : ¬Rings (encode w k) := fun a => (Nat.not_le_of_gt big) ((threshold _ _).mp a)
  obtain ⟨lt,atSlot,out⟩ := reset_count u v b i low
  change t<stop w.length k at lt
  refine ⟨no,lt,?_,?_⟩
  · rw [ordinary,shift,Int.sub_add_cancel]
    exact atSlot
  rw [ordinary,move]
  intro r hr
  rw [translate,Int.zero_add,
    show (r:Int)+(↑(stop w.length k)-↑t)=↑r+↑d by unfold d;omega]
  have e := out r (by omega)
  rw [frame,Int.zero_add] at e
  exact e

end Rule30.ClockLimit
