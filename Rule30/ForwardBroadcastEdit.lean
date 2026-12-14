import Rule30.ForwardBroadcastCycle

/-!
Two diagnostic edits at a receiver. Reversing B at the write
reverses C at the result and the destination on the next visit.
Reversing C at the result reverses every subsequent destination.
The ordinary running theorem contains no edits.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through flipSite earlier)

def Chosen (b : Block) (x : Tape) (start k : Nat) (q : Bool) :=
  (b.view x (b.period*(k+1)+afterAt b-start)).targets=
    (b.view x (b.period*(k+1)+beforeAt b-start)).targets.toggle q

def later (b : Block) (k : Nat) := b.period*(k+1)+loadAt b-resultAt b

variable {b : Block} {x : Tape}

theorem at_write (h : Active b) (e : Through x (steps b.base (writeAt b)) b.d) :
    let w := (planFor b).compute b.power (frame x b.d).low
    (b.view x (resultAt b-writeAt b)).low=w ∧
    (b.view x (b.period+loadAt b-writeAt b)).low=w ∧
    Chosen b x (writeAt b) 0 (w.c ^^ (planFor b).swap) := by
  have a := lift (s:=b.slot) (x:=b.base) (z:=b.base) (fun _ _ => rfl) e
  have p := operation h a
  have u := transfer h a
  have f : result b (passes x (writeAt b))=
      (planFor b).compute b.power (write b (passes x (writeAt b))) := by
    rw [p.2.1,p.1,Dates.computed]
  have r := p.2.2.1.trans f
  dsimp only at u
  rw [f] at u
  have := ordered h
  unfold result write at f
  unfold load write at r
  unfold write at u
  rw [b.now,b.undo x (by omega)] at f
  have j (t : Nat) : b.view (steps (passes x (writeAt b)) b.period) t=
      b.view x (b.period+t-writeAt b) := by
    rw [←b.undo _ (by omega : writeAt b≤b.period+t),Block.view,Block.view,steps_add]
  rw [b.now,j] at r
  rw [b.now,j,j] at u
  unfold Chosen
  rw [Nat.mul_one]
  exact ⟨f,r,u⟩

theorem change_B (h : Active b) (e : Through x (steps b.base (writeAt b)) b.d) :
    let z := flipSite x (b.d+2)
    let c := (b.view x (resultAt b-writeAt b)).raw.c
    let d := (b.view z (resultAt b-writeAt b)).raw.c
    d=(!c) ∧ Chosen b x (writeAt b) 0 (c ^^ (planFor b).swap) ∧
      Chosen b z (writeAt b) 0 (!(c ^^ (planFor b).swap)) := by
  let z := flipSite x (b.d+2)
  have a : Through z (steps b.base (writeAt b)) b.d :=
    fun i t => (earlier _ (show b.d<b.d+2 by omega) i t).trans (e _ t)
  have j : (frame z b.d).low=(frame x b.d).low.reprogram := by
    simp [z,frame,Frame.low,take,cells,flipSite,Triple.reprogram]
  have q : ((planFor b).compute b.power (frame z b.d).low).c=
      (!((planFor b).compute b.power (frame x b.d).low).c) := by
    rw [j]
    simp [Dates.compute,Triple.reprogram,Bool.not_xor,Bool.xor_not]
  have s := at_write h e
  have t := at_write h a
  have v := congrArg Triple.c s.1
  have w := congrArg Triple.c t.1
  change (b.view x _).raw.c=_ at v
  change (b.view z _).raw.c=_ at w
  dsimp only
  rw [v]
  have r := t.2.2
  rw [q,Bool.not_xor] at r
  exact ⟨w.trans q,s.2.2,r⟩

theorem future (h : Active b) (e : Through x (steps b.base (resultAt b)) b.d) (k : Nat) :
    let r := (b.view x (later b k)).raw.c
    Chosen b x (resultAt b) k (r ^^ (planFor b).swap) := by
  have a := lift (s:=b.slot) (x:=b.base) (z:=b.base) (fun _ _ => rfl) e
  have v := h.circuit.retain a (k+1)
  have g := (operation h v).2.2.2
  have := ordered h
  have j (t : Nat) :
      b.view (b.slot.visit (passes x (resultAt b)) (k+1)) t=
        b.view x (b.period*(k+1)+t-resultAt b) := by
    have p : resultAt b≤b.period*(k+1)+t := by rw [Nat.mul_succ];omega
    rw [←b.undo _ p,Block.view,Block.view,Place.visit,steps_add]
    rfl
  unfold address load at g
  rw [j,j,j] at g
  exact g

theorem change_C (h : Active b) (e : Through x (steps b.base (resultAt b)) b.d) (k : Nat) :
    let z := flipSite x (b.d+3)
    let r := (b.view x (later b k)).raw.c ^^ (planFor b).swap
    Chosen b x (resultAt b) k r ∧ Chosen b z (resultAt b) k (!r) := by
  let z := flipSite x (b.d+3)
  have p : Through z x (b.d+2) := earlier x (by omega)
  have q : ForwardCarry.Difference z x ⟨b.d+2⟩ :=
    ⟨p,by simp [z,ForwardCarry.Gate.site,flipSite]⟩
  have a : Through z (steps b.base (resultAt b)) b.d :=
    fun i t => (p i (by omega)).trans (e _ t)
  have c : (b.view z (later b k)).raw.c=(!(b.view x (later b k)).raw.c) := (q.time _).bit
  have u := future h a k
  dsimp only at u
  rw [c,Bool.not_xor] at u
  exact ⟨future h e k,u⟩

end Rule30.ForwardBroadcast
