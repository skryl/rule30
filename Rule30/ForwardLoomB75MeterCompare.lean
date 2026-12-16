import Rule30.ForwardLoomB75MeterSupply

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

def slot (n : Nat) : Slot := ⟨n%7,Nat.mod_lt _ (by decide)⟩
def hit (x : Row) := x (-2)=false ∧ x (-1)=false

variable {x : Row} {m : Slot} {n : Nat}

theorem slot_next (n : Nat) : tick false (slot n)=slot (n+1) := by
  apply Fin.ext
  change (n%7+1)%7=(n+1)%7
  rw [Nat.mod_add_mod]

theorem Ready.wait (g : Ready x (slot 0)) (n : Nat) :
    Ready (run x (524288*n)) (slot n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←slot_next]
    exact ih.next

theorem Ready.resetMore (g : Ready x m) (n : Nat) :
    Ready (run (setPin x true) (524288*(n+1))) (slot (n+1)) := by
  induction n with
  | zero => exact g.after true
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←slot_next]
    exact ih.next

theorem Ready.reset (g : Ready x m) (h : 0<n) :
    Ready (run (setPin x true) (524288*n)) (slot n) := by
  cases n with
  | zero => contradiction
  | succ n => exact g.resetMore n

theorem Ready.read (g : Ready x (slot n)) : x 6=true ↔ good (524288*n) := by
  have w : ∀u : Slot,6<width (phase u) := by decide
  have e : ∀u : Slot,(data (phase u)).testBit 6=true ↔ good (524288*u.val) := by
    unfold good
    decide +kernel
  have a : (524288*(slot n).val)%7=(524288*n)%7 := Nat.mul_mod_mod _ _ _
  rw [←show (data (phase (slot n))).testBit 6=x 6 from g.word _ (w _),e]
  unfold good
  rw [a]

theorem Ready.sensor (g : Ready x m) (pulse : Bool) :
    hit (run (setPin x pulse) 1) ↔ pulse=true ∧ x 6=true := by
  let z := batch (List.replicate 4 327684) (payload 0 (guide middle (last stock)))
  have a : inline x z (phase m) := g.installed
  have b : x (-1)=false := (lowWord a 18 (by decide)).symm
  have c : x (-2)=false := (lowWord a 17 (by decide)).symm
  have e : ∀u : Slot,6<width (phase u) := by decide
  have d : x 0= !x 6 := by
    have j : ∀u : Slot,(data (phase u)).testBit 0= !(data (phase u)).testBit 6 :=
      by decide +kernel
    exact (g.word 0 (by have := e m;omega)).symm.trans
      ((j m).trans (congrArg (!·) (g.word 6 (e m))))
  change Rule30.localRule (!pulse) (x (-2)) (x (-1))=false ∧
    Rule30.localRule (x (-2)) (x (-1)) (x 0)=false ↔ _
  rw [b,c,d]
  cases pulse <;> cases x 6 <;> decide

theorem Ready.compare (g : Ready x (slot n)) (pulse : Bool) :
    hit (run (setPin x pulse) 1) ↔ pulse=true ∧ good (524288*n) := by
  rw [g.sensor,g.read]

theorem Ready.gap (g : Ready x m) (d : Nat) (pos : 0<d) (h : 524288 ∣ d) :
    let z := run (setPin x true) d
    Ready z (slot (d/524288)) ∧
      (z 6=true ↔ good d) ∧ (hit (run (setPin z true) 1) ↔ good d) := by
  obtain ⟨n,rfl⟩ := h
  have a := g.reset (n:=n) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0<524288)]
  exact ⟨a,a.read,by rw [a.compare,eq_self,true_and]⟩

end Rule30.ForwardLoom.B75.Meter
