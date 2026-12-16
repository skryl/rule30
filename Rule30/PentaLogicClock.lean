import Rule30.PentaLogicRanks
import Rule30.PentaLogicSource

/-! Read the program bit from the row. The moving observer takes
neither operand as an argument. All computed openings and all
append masks through the last singleton are on that same row. -/
namespace Rule30.Penta.Logic
open Needle (Stamp)
set_option Elab.async false

def observer (x : Row) (k : Nat) :=
  Needle.walk (program (x 220118))
    (fun t i => Ruler.frame (Ruler.frame x 32) (2*t) (220116+↑(ray i))) 3 k

theorem mode (p a b : Bool) : row p a b 220118=p := by
  rw [pins,if_neg (by decide),if_neg (by decide),if_pos (by decide)]

theorem start (p a b : Bool) : Needle.Loaded (scene p a b) (input a b) := by
  intro i h
  change i<3 at h
  rcases i with _|_|_|i
  · exact masks p a b 0
  · exact masks p a b 1
  · exact masks p a b 2
  omega

theorem visit (p a b : Bool) (k : Nat) :
    observer (row p a b) k=Needle.walk (program p) (scene p a b) 3 k := by
  rw [observer,mode]
  rfl

def calendar (p a b : Bool) (k : Nat) := Needle.book (key p a b) k (tape p a b k)

theorem date (p a b : Bool) (i : Fin 6) :
    observer (row p a b) i.val=calendar p a b i.val := by
  have g := active p a b i
  have h := Needle.dates (start p a b) (p:=program p) (k:=i.val)
    (Needle.smaller (clock p a b) g.2) (Veil.earlier_live _ _ _ g.1)
  rw [visit]
  refine h.trans ?_
  change Needle.book (scene p a b 0) i.val (tape p a b i.val)=_
  rw [calendar,Needle.book,Needle.book,Needle.pack_eq i.val _
    (M:=scene p a b 0) (N:=key p a b)
    (fun j _ l => masks p a b ⟨j,Nat.lt_of_lt_of_le l g.2⟩)]

theorem head (p a b : Bool) (i : Fin 6) :
    scene p a b (observer (row p a b) i.val).date i.val=
    (tape p a b i.val).head?.getD false := by
  rw [visit]
  have g := active p a b i
  exact Needle.physical (start p a b) (Needle.smaller (clock p a b) g.2) g.1

theorem write (p a b : Bool) (i : Fin 5) :
    let x := row p a b
    let z := observer x i.val
    let y := observer x (i.val+1)
    let t := Needle.due i.val y.extent
    z.date<t ∧ t<y.date ∧ ∀j<y.extent,scene p a b t j=key p a b j := by
  let k : Fin 6 := ⟨i.val,by omega⟩
  let l : Fin 6 := ⟨i.val+1,by omega⟩
  have f := active p a b l
  have g := Needle.order (start p a b) (p:=program p) (k:=i.val)
    (Needle.smaller (clock p a b) f.2) (active p a b k).1
  dsimp only
  refine ⟨by rw [visit,visit];exact g.1,by rw [visit];exact g.2,?_⟩
  have r : (observer (row p a b) (i.val+1)).extent≤6 := by
    rw [date p a b l]
    exact f.2
  intro j u
  exact (Needle.masks (Needle.smaller (clock p a b) r) j u).trans
    (masks p a b ⟨j,by omega⟩)

theorem shared (p a b : Bool) : observer (row p a b) 5=⟨6,640⟩ := by
  have h : calendar p a b 5=⟨6,640⟩ := by cases p <;> cases a <;> cases b <;> decide +kernel
  exact (date p a b 5).trans h

theorem contact (p a b : Bool) : run (row p a b) 1312 221428=output p a b := by
  have g : scene p a b (observer (row p a b) 5).date 5=
      (tape p a b 5).head?.getD false := head p a b 5
  rw [shared,(born p a b).2,sample] at g
  change run (row p a b) (32+2*640) (220116+↑(ray 5)+↑(32+2*640:Nat))=output p a b at g
  rw [show 32+2*640=1312 by decide,
    show (220116:Int)+↑(ray 5)+↑(1312:Nat)=221428 by decide] at g
  exact g

end Rule30.Penta.Logic
