import Rule30.DrumEastLampMealyFeedback

/-! An ordinary XNOR shift has a distinctive fourth marker.
Its appearance will signal an unconditional event. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Packet (Has evolve agree)
open Plan.Packed (join ones)
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (Held shifted)
open Roll (atSame plain safePlain)
open Stream.Reader (view part crop recover)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def marker := 5846753954726
def observes (z : Row) :=
  (List.range 45).all fun i => z (-38+i)==marker.testBit i

theorem observed (z : Row) : observes z=true ↔ Has z (-38) 45 marker := by
  simp only [observes,List.all_eq_true,List.mem_range,beq_iff_eq,Has]
  exact ⟨fun h i l => (h i l).symm,fun h i l => (h i l).symm⟩

def west := 12398314520561351994114657098053741
def block := join 1 114 west tip

theorem prefixCommands : ∀k : Fin 6,
    crop (evolve block (13*k.val)) (95-19*k.val) 19=(Gate.commands 9)[k.val]! := by
  decide +kernel

theorem localMark : crop (evolve block 45) 11 45=marker := by decide +kernel

theorem prefixBlock {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.commands 9++ys) 729 (Gate.ready a b false)) :
    Has x (-114) 149 block := by
  let y : Row := fun i => if i<0 then west.testBit (i+114).toNat else x i
  have strip : Has y (-114) 114 west := by
    intro i l
    simp only [y,if_pos (show -114+(i:Int)<0 by omega),
      show (-114+(i:Int)+114).toNat=i by omega]
  have right : Has y 0 35 tip := by
    intro i l
    rw [h.data.replace (by decide) (known a b) i l]
    exact (if_neg (show ¬(0+(i:Int)<0) by omega)).symm
  have trial : Has y (-114) 149 block := strip.append right
  have read (k : Nat) (l : k<6) (i : Nat) (v : i<19) :
      frame x k (-19+i)=frame y k (-19+i) := by
    have e : k<(Gate.commands 9).length := l
    have r := prefixCommands ⟨k,l⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem e,
      Option.getD_some] at r
    have p := part (trial.after (m:=114-19*k) (13*k) (by omega))
      (95-19*k) 19 (by omega)
    rw [← Stream.Reader.command h.tape (Gate.checked 9).1 k e i v,← r,p i v,frame]
    congr 1
    omega
  have u := recover (n:=6) (x:=x) (y:=y) (fun i hi => (if_neg (by omega)).symm) read
  intro i hi
  exact (trial i hi).trans (u 114 (by decide) _ (by omega)).symm

theorem image {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.commands 9++ys) 729 (Gate.ready a b false)) :
    Has (run x 45) (-58) 45 marker := by
  have u := part ((prefixBlock h).after (m:=56) 45 (by decide)) 11 45 (by decide)
  rw [localMark] at u
  exact u

theorem preamble {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.script 9++ys) 690 (wide a b)) :
    Held (frame x 329) (Gate.commands 9++(plain 244++(plain 81++ys))) 729
      (Gate.ready a b false) := by
  rw [Gate.script,Gate.leg,Gate.finish,List.append_assoc,List.cons_append,List.append_assoc,
    List.append_assoc,List.append_assoc] at h
  obtain ⟨_,u⟩ := emit (h.pass safeApproach (positioned a b)) false
  rw [ordinary,← frame_add] at u
  have e := u.pass Gate.protectedStem (Gate.before a b false)
  rw [← frame_add] at e
  exact e

theorem picture (p : Program) (a b : Bool) (tail : Row) (j : Nat)
    (q : (p j).1=9) :
    observes (view (row p a b tail) (7247+8580*j))=true := by
  have h := ready p a b tail j 0
  rw [issued,script,q,if_pos (by decide)] at h
  have u := image (preamble h)
  apply (observed _).mpr
  intro i l
  rw [u i l,camera]
  exact atSame rfl (by omega)

end Rule30.DrumEast.Lamp.Branch.Filter
