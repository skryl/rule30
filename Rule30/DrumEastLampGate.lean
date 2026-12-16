import Rule30.DrumEastLampGateProgram

/-! The unmodified orbit reads its computed write before the next
slot's port. The intervening pin still carries the other bit. -/
namespace Rule30.DrumEast.Lamp.Gate
open Recurrent (frame frame_add frame_zero translate)
open DrumMirror.Rail (Held copies shift shifted)
open Roll (atSame plain safePlain)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 40000000

def storedTime (j : Nat) := 11505+8580*j
def storedSite (j : Nat) := -4804-3960*(j:Int)

theorem order (j : Nat) :
    lightTime j<writeTime j ∧ writeTime j<storedTime j ∧ storedTime j<time (j+1) ∧
    time (j+1)<writeTime (j+1) ∧ writeTime (j+1)<time (j+2) := by
  unfold lightTime writeTime storedTime time
  omega

theorem cell : ∀a b,(wide a b).testBit 518=b := by decide +kernel

theorem Live.stored {x : Row} {a b : Bool} {p : Program} {j : Nat}
    (h : Live p j x a b) : x 518=b :=
  ((h 0).data 518 (by decide)).symm.trans (cell a b)

section
variable (p : Program) (a b : Bool) (tail : Row) (j : Nat)

theorem alignment (i : Int) :
    run (frame (epoch (base p a b tail) j) 51) 8 i=
    run (row p a b tail) (lightTime j) (i-(1668+3960*(j:Int))) := by
  rw [epoch,← frame_add]
  unfold frame
  rw [translate,← run_add,row,shifted]
  unfold lightTime
  exact atSame (by omega) (by omega)

theorem visible :
    let x := row p a b tail
    let s := state p a b j
    let w := result (p j) s.1 s.2
    run x (time j) (site j)=s.1 ∧ run x (lightTime j) (lightSite j)=s.1 ∧
    run x (writeTime j) (writeSite j)=w ∧ run x (storedTime j) (storedSite j)=w := by
  dsimp only
  have e := (active p a b tail j).pin
  have v := (active p a b tail j).emit
  have u := (active p a b tail j).port false
  have r := (active p a b tail (j+1)).stored
  rw [alignment,show 11-(1668+3960*(j:Int))=lightSite j by unfold lightSite;omega] at v
  rw [physical,Bool.xor_false] at u
  rw [epoch,← frame_add,frame] at e u
  rw [epoch,frame,state] at r
  refine ⟨?_,v,?_,?_⟩
  · rw [row,shifted]
    refine Eq.trans ?_ e
    unfold time site
    exact atSame (by omega) (by omega)
  · rw [row,shifted]
    refine Eq.trans ?_ u
    unfold writeTime writeSite
    exact atSame (by omega) (by omega)
  rw [row,shifted]
  refine Eq.trans ?_ r
  unfold storedTime storedSite
  exact atSame (by omega) (by omega)

theorem pitch :
    let x := row p a b tail
    Penta.Tern.pin x (block j)=(state p a b j).1 ∧
    Penta.Tern.lamp x (block j+2)=(state p a b j).1 ∧
    Penta.Tern.holds x (block j) (Penta.Tern.phase true) := by
  have e := visible p a b tail j
  refine ⟨?_,?_,?_⟩
  · rw [Penta.Tern.pin,Penta.Tern.frame]
    refine Eq.trans ?_ e.1
    unfold block time site
    exact atSame (by omega) (by omega)
  · rw [Penta.Tern.lamp]
    refine Eq.trans ?_ e.2.1
    unfold block lightTime lightSite
    exact atSame (by omega) (by omega)
  have u := (active p a b tail j).first
  rw [epoch,← frame_add] at u
  have g (v : Bool) : 975945+2048*v.toNat=DrumPitch.Carry.feed true v := by cases v <;> rfl
  rw [g] at u
  rw [DrumPitch.Carry.display]
  have d : DrumPitch.Carry.stage (row p a b tail) (block j)=frame (base p a b tail) (225+660*j+45) := by
    funext i
    rw [DrumPitch.Carry.stage,row,shifted,frame]
    unfold block
    exact atSame (by omega) (by omega)
  rw [d]
  exact DrumPitch.Carry.phaseIn (b:=(state p a b j).1) u

/-- The pending bit is already present before the write. Only its pin
observation is later. Both physical readbacks agree with the write port. -/
theorem feedback :
    let x := row p a b tail
    let w := run x (writeTime j) (writeSite j)
    w=result (p j) (Penta.Tern.lamp x (block j+2)) (state p a b j).2 ∧
    run x (storedTime j) (storedSite j)=w ∧
    Penta.Tern.pin x (block (j+1))=(state p a b j).2 ∧
    Penta.Tern.pin x (block (j+2))=w := by
  dsimp only
  have v := visible p a b tail j
  rw [v.2.2.1,v.2.2.2,(pitch p a b tail j).2.1,(pitch p a b tail (j+1)).1,
    (pitch p a b tail (j+2)).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A single physical flip of the lamp, with the same unread program,
changes only the lamp argument of this slot's gate. -/
theorem diagnostic :
    let z := invert (row p a b tail) j
    let s := state p a b j
    let w := result (p j) (!s.1) s.2
    run z 6856 (writeSite j)=w ∧ run z 7909 (storedSite j)=w ∧
    run z 8494 (site (j+1))=s.2 ∧ run z 17074 (site (j+2))=w := by
  dsimp only
  let z := invert (row p a b tail) j
  let y := epoch (base p a b tail) j
  have e : trial (frame y 51) true=shift z (1668+3960*(j:Int)) := by
    funext i
    unfold y z
    rw [trial,if_pos rfl,Recurrent.toggle,alignment,shift,invert,Recurrent.toggle]
    unfold lightSite
    split <;> split <;> first | rfl | omega
  have c : contact y true=shift (run z 6856) (offset j) := by
    funext i
    unfold contact frame exit
    rw [translate,← run_add]
    unfold frame at e
    rw [e,shifted,shift]
    unfold offset
    exact atSame (by omega) (by omega)
  have n : next y true=shift (run z 7909) (5322+3960*(j:Int)) := by
    funext i
    rw [next,frame,c,shifted,← run_add,shift]
    unfold offset
    exact atSame (by omega) (by omega)
  have h := (active p a b tail j).port true
  rw [c,shift,Bool.xor_true,show 517-offset j=writeSite j by unfold offset writeSite;omega] at h
  have d := (active p a b tail j).transfer true
  rw [n,Bool.xor_true] at d
  have r := d.stored
  rw [shift,show 518-(5322+3960*(j:Int))=storedSite j by unfold storedSite;omega] at r
  have u := d.pin
  have v := d.advance.pin
  rw [frame,shifted,← run_add] at u
  rw [← frame_add,frame,shifted,← run_add] at v
  refine ⟨h,r,Eq.trans ?_ u,Eq.trans ?_ v⟩
  · unfold site
    exact atSame (by omega) (by omega)
  unfold site
  exact atSame (by omega) (by omega)

end

/-! Additional waits preserve both bits. Three 100-command holds
give 100 Pitch blocks, keeping all subsequent samples on the grid. -/
def hold := plain 19++plain 81
def waitFor (n : Nat) := copies hold (3*n)

variable {x : Row} {ys : List Nat} {a b : Bool} {g : Op}

theorem held (h : Held x (hold++ys) 690 (wide a b)) :
    Held (frame x 100) ys 690 (wide a b) := by
  rw [hold,List.append_assoc] at h
  have z := (release (h.pass (safePlain 19) (openPort a b))).2
  rw [← frame_add] at z
  exact z

theorem idle {k : Nat} (h : Held x (copies hold k++ys) 690 (wide a b)) :
    Held (frame x (100*k)) ys 690 (wide a b) := by
  induction k generalizing x with
  | zero => rw [Nat.mul_zero,frame_zero];exact h
  | succ k ih =>
    rw [copies,List.append_assoc] at h
    rw [Nat.mul_succ,Nat.add_comm,frame_add]
    exact ih (held h)

theorem retain {n : Nat} (h : Held x (waitFor n++ys) 690 (wide a b)) :
    Held (frame x (300*n)) ys 690 (wide a b) := by
  rw [show 300*n=100*(3*n) by omega]
  exact idle h

theorem generated (h : Held x (script g++ys) 690 (wide a b)) :
    run (frame x 51) 8 11=a ∧ frame x 579 517=result g a b ∧
    Held (frame x 660) ys 690 (wide b (result g a b)) := by
  have z := cycle h false
  rw [automatic,physical,Bool.xor_false] at z
  exact ⟨(activity h false).1,z⟩

theorem read (h : Held x (script g++ys) 690 (wide a b)) :
    frame x 45 11=a := by
  rw [script,List.append_assoc] at h
  exact ((Lamp.first h) 11 (by decide)).symm.trans (by cases a <;> rfl)

theorem delayed {n m : Nat} {q r : Op}
    (h : Held x (script g++(waitFor n++(script q++(waitFor m++(script r++ys)))))
      690 (wide a b)) :
    let w := result g a b
    run (frame x 51) 8 11=a ∧ frame x 579 517=w ∧ frame x 660 518=w ∧
    frame x (705+300*n) 11=b ∧ frame x (1365+300*(n+m)) 11=w ∧
    Held (frame x (1320+300*(n+m))) (script r++ys) 690 (wide w (result q b w)) := by
  have v := generated h
  have d := retain v.2.2
  have e := read d
  have u := retain (generated d).2.2
  rw [← frame_add,← frame_add,show 660+(300*n+45)=705+300*n by omega] at e
  rw [← frame_add,← frame_add,← frame_add,
    show 660+(300*n+(660+300*m))=1320+300*(n+m) by omega] at u
  have c := read u
  rw [← frame_add,show 1320+300*(n+m)+45=1365+300*(n+m) by omega] at c
  exact ⟨v.1,v.2.1,(v.2.2.data 518 (by decide)).symm.trans (cell ..),e,c,u⟩

end Rule30.DrumEast.Lamp.Gate
