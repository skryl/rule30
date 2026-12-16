import Rule30.DrumPitchPortTable

/-! Changing only the two raw port cells preserves the whole unread
western half-line. The local check uses a nine-tick cut after replacing
the arbitrary east by a blank one on each branch. -/
namespace Rule30.DrumPitch.Port
open Packet Plan.Packed
open DrumMirror.Rail (Held Tape)
open Two.Feedback.Control.Dense (shielded cmd)
open Recurrent (frame)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

def put (x : Row) (u v : Bool) : Row := fun i =>
  if i= -4 then u else if i= -1 then v else x i

def blank (x : Row) : Row := fun i => if i<0 then x i else false

def cut (a : Nat) (u v : Bool) := evolve (join 1 3 a (join 1 19 (head u v) 0)) 9

theorem selectors : ∀ u v r s (i : Fin 19), (head u v).testBit i.val=
    (if i.val=15 then u else if i.val=18 then v else (head r s).testBit i.val) := by
  decide +kernel

theorem strip : ∀ u v (a : Fin 8), agree 11 (cut a.val u v) (cut a.val true true)=true := by
  decide +kernel

variable {x : Row} {u v b r s : Bool} {ys : List Nat}

theorem written (p : Has x (-19) 19 (head r s)) (u v : Bool) :
    Has (put x u v) (-19) 19 (head u v) := by
  intro i l
  have e := selectors u v r s ⟨i,l⟩
  change (head u v).testBit i=(if i=15 then u else if i=18 then v else _) at e
  rw [e,put,p i l]
  have h : (-19:Int)+i= -4 ↔ i=15 := by omega
  have k : (-19:Int)+i= -1 ↔ i=18 := by omega
  simp only [h,k]

theorem erased (p : Has x (-19) 19 (head u v)) (i : Int) (l : i<0) :
    frame x 1 i=frame (blank x) 1 i := by
  have e := Routing.Op.shield (shielded (protectedHead u v)) p
    (y:=blank x) (fun j h => by rw [blank,if_pos h]) i l
  change run x 13 (i+13-19)=run (blank x) 13 (i+13-19) at e
  rw [show i+13-19=i-6 by omega] at e
  exact e

theorem near {a : Nat} (l : a<8) (r : Has x (-22) 3 a) (p : Has x (-19) 19 (head u v)) :
    Has (run (blank x) 9) (-13) 11 (cut a true true) := by
  have w : Has (blank x) (-22) 3 a := by
    intro i h
    rw [blank,if_pos (by omega),r i h]
  have y : Has (blank x) (-19) 19 (head u v) := by
    intro i h
    rw [blank,if_pos (by omega),p i h]
  have d : Has (blank x) 0 7 0 := by
    intro i h
    rw [blank,if_neg (by omega)]
    simp
  have g := (w.append (y.append d)).after (m:=11) 9 (by decide)
  exact g.replace (by decide) (strip u v ⟨a,l⟩)

theorem quiet (p : Has x (-19) 19 (head r s)) (u v : Bool) (i : Int) (l : i<0) :
    frame (put x u v) 1 i=frame x 1 i := by
  rw [erased (written p u v) i l,erased p i l]
  change run (blank (put x u v)) 13 (i-6)=run (blank x) 13 (i-6)
  rw [show 13=9+4 by rfl,run_add,run_add]
  apply light_cone
  intro j _ hi
  by_cases far : j < -13
  · apply light_cone
    intro k _ right
    rw [blank,blank,put,if_neg (show k≠ -4 by omega),if_neg (show k≠ -1 by omega)]
  let f (k : Nat) := x (-22+k)
  have a : Has x (-22) 3 (pack f 3) := by
    intro k h
    simp [pack_bit,h,f]
  have d : Has (put x u v) (-22) 3 (pack f 3) := by
    intro k h
    rw [put,if_neg (by omega),if_neg (by omega),a k h]
  have len : pack f 3<8 := pack_lt _ _
  have w : (j+13).toNat<11 := by omega
  have e := (near len d (written p u v) _ w).symm.trans (near len a p _ w)
  rwa [show (-13:Int)+↑(j+13).toNat=j by omega] at e

theorem inject (h : Held x (gate r s++ys) 12 (source 5 b)) (u v : Bool) :
    Held (jump (put x u v)) ys 12 (source 1 (applyBit u v b)) := by
  obtain ⟨a,t⟩ := (show Tape x (head r s::(rest++ys)) from h.tape).next
    (protectedHead r s)
  apply act (written a u v)
  · intro i l
    rw [put,if_neg (by omega),if_neg (by omega),h.data i l]
  intro i lo hi
  exact (quiet a u v i hi).trans (t i lo hi)

end Rule30.DrumPitch.Port
