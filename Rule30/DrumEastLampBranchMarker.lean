import Rule30.DrumEastLampBranchMachine

/-! Gate 6 is reserved for the last slot of a transition. Its
distinctive 45-bit stamp appears simultaneously with both state bits. -/
namespace Rule30.DrumEast.Lamp.Branch
open Packet (Has evolve agree)
open Plan.Packed (join ones)
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (Held shifted)
open Roll (atSame plain safePlain)
open Stream.Reader (view part crop recover)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def marker := 23943106602816
def observes (z : Row) :=
  (List.range 45).all fun i => z (-38+i)==marker.testBit i

theorem observed (z : Row) : observes z=true ↔ Has z (-38) 45 marker := by
  simp only [observes,List.all_eq_true,List.mem_range,beq_iff_eq,Has]
  exact ⟨fun h i l => (h i l).symm,fun h i l => (h i l).symm⟩

def west := 14969960140583488460428103999671519
def tip := 15613175936
def block := join 1 114 west tip

theorem known : ∀a b,agree 35 (Gate.ready a b false) tip=true := by decide +kernel

theorem prefixCommands : ∀k : Fin 6,
    crop (evolve block (13*k.val)) (95-19*k.val) 19=(Gate.commands 6)[k.val]! := by
  decide +kernel

theorem localMark : crop (evolve block 45) 11 45=marker := by decide +kernel

theorem localPair : ∀a b,
    let x := evolve (join 1 19 377894 (Gate.ready a b false)) 45
    x.testBit 30=b ∧ x.testBit 35=xor a b := by decide +kernel

theorem prefixBlock {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.commands 6++ys) 729 (Gate.ready a b false)) :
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
    have e : k<(Gate.commands 6).length := l
    have r := prefixCommands ⟨k,l⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem e,
      Option.getD_some] at r
    have p := part (trial.after (m:=114-19*k) (13*k) (by omega))
      (95-19*k) 19 (by omega)
    rw [← Stream.Reader.command h.tape (Gate.checked 6).1 k e i v,← r,p i v,frame]
    congr 1
    omega
  have u := recover (n:=6) (x:=x) (y:=y) (fun i hi => (if_neg (by omega)).symm) read
  intro i hi
  exact (trial i hi).trans (u 114 (by decide) _ (by omega)).symm

theorem image {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.commands 6++ys) 729 (Gate.ready a b false)) :
    Has (run x 45) (-58) 45 marker ∧ run x 45 56=b ∧ run x 45 61=xor a b := by
  have u := part ((prefixBlock h).after (m:=56) 45 (by decide)) 11 45 (by decide)
  rw [localMark] at u
  have t : Has x (-19) 19 377894 := (h.tape.next
    (q:=377894) (qs:=[64296,439790,439458,108103,269471]++ys)
    (List.all_eq_true.mp (Gate.checked 6).1 _ (by decide))).1
  have p := (t.append h.data).after (m:=36) 45 (by decide)
  exact ⟨u,(p 30 (by decide)).symm.trans (localPair a b).1,
    (p 35 (by decide)).symm.trans (localPair a b).2⟩

theorem preamble {x : Row} {ys : List Nat} {a b : Bool}
    (h : Held x (Gate.script 6++ys) 690 (wide a b)) :
    Held (frame x 329) (Gate.commands 6++(plain 244++(plain 81++ys))) 729
      (Gate.ready a b false) := by
  rw [Gate.script,Gate.leg,Gate.finish,List.append_assoc,List.cons_append,List.append_assoc,
    List.append_assoc,List.append_assoc] at h
  obtain ⟨_,u⟩ := emit (h.pass safeApproach (positioned a b)) false
  rw [ordinary,← frame_add] at u
  have e := u.pass Gate.protectedStem (Gate.before a b false)
  rw [← frame_add] at e
  exact e

theorem camera (p : Program) (a b : Bool) (tail : Row) (j : Nat) (i : Int) :
    view (row p a b tail) (7247+8580*j) i=
      run (frame (origin p a b tail j) 329) 45 (i-20) := by
  rw [view,origin,← frame_add]
  unfold frame
  rw [translate,← run_add,row,DrumMirror.Rail.shifted,Stream.Reader.path]
  exact atSame (by omega) (by omega)

theorem picture (p : Program) (a b : Bool) (tail : Row) (j : Nat)
    (q : (p j).1=6) :
    let z := view (row p a b tail) (7247+8580*j)
    let r := state p a b (j+1)
    observes z=true ∧ z 76=r.1 ∧ z 81=r.2 := by
  have h := ready p a b tail j 0
  rw [issued,script,q,if_pos (by decide)] at h
  obtain ⟨x,v,w⟩ := image (preamble h)
  dsimp only
  refine ⟨(observed _).mpr ?_,?_,?_⟩
  · intro i l
    rw [x i l,camera]
    exact atSame rfl (by omega)
  · rw [camera]
    exact v
  rw [camera,state,q,step,write,if_pos (by decide)]
  exact w.trans ((show ∀a b : Bool,xor a b=Gate.result (gate 6) a b by decide) _ _)

end Rule30.DrumEast.Lamp.Branch
