import Rule30.DrumPocketStep

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! A common startup for all programs. The initial row depends on
the operands only at two literal cells. -/
open March (joined cropped)
open ThreadPair (source middle valid feed check select)

theorem load {n x m y : Nat} {z p : Row} (e : valid n x m y=true) (w : West z (field .send p))
    (a : word z (-1) n=x) : West (view (run z 39) (-18)) p ∧
    word (view (run z 39) (-18)) (-1) m=y := by
  rw [valid,Bool.and_eq_true] at e
  obtain ⟨n0,l,g⟩ := of_decide_eq_true e.1
  have h := pass false w (fun v i=>word v (-19) (18+n-i)=feed n x i) (by
    intro q
    change word z (-19) 18=ThreadPair.head at q
    rw [Nat.sub_zero,joined,q,show (-19:Int)+↑(18:Nat)= -1 by decide,a,feed]) (by
    intro v i r h s
    change v (-20)=ThreadPair.west.testBit i at s
    change word v (-19) (18+n-i)=feed n x i at h
    constructor
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp e.2 i (List.mem_range.mpr r)) with t|t
      · exact .inl t
      right
      rw [beq_iff_eq,←h,Center.word_bit _ _ (by omega : 0<18+n-i)] at t
      exact t
    change word (step (act false i v)) (-19) (18+n-(i+1))=feed n x (i+1)
    rw [act,if_neg (by simp),show (-19:Int)= -20+1 by decide,Center.Masks.word_next,s,
      show (-20:Int)+1= -19 by decide,show 18+n-(i+1)+1=18+n-i by omega,h,feed])
  have d := h.2 39 (by decide)
  rw [after,normal] at h
  change word (evolve z false 39) (-19) (18+n-39)=feed n x 39 at d
  rw [normal] at d
  refine ⟨h.1,?_⟩
  rw [Center.words_equal (y:=run z 39) (b:= -19) (fun i _=>by rw [view];congr 1;omega),
    ←cropped _ _ _ _ l,d,g]

def boot (p : Row) (a b : Bool) : Row := fun j=>
  if j< -1 then field .send (field .send p) j else ThreadPair.seed a b j

def installed (z : Row) := view (run z 78) (-36)

theorem start (p : Row) (a b : Bool) :
    West (installed (boot p a b)) p ∧ Data (installed (boot p a b)) (select a b) := by
  have w : West (boot p a b) (field .send (field .send p)) := fun j l=>by rw [boot,if_pos l]
  have e : word (boot p a b) (-1) 54=source a b := by
    rw [Center.words_equal (y:=ThreadPair.seed a b) (b:= -1)
      (fun i _=>by rw [boot,if_neg (by omega)])]
    cases a <;> cases b <;> decide +kernel
  have r := load (check a b).1 w e
  have f := load (check a b).2 r.1 r.2
  generalize boot p a b=z at f ⊢
  rw [show view (run (view (run z 39) (-18)) 39) (-18)=installed z by
    funext j
    rw [installed,view_run,view,view,view,←run_add,
      show (-18:Int)+(-18+j)= -36+j by omega]] at f
  exact f

theorem inputs (p : Row) (a b : Bool) : boot p a b 5=a ∧ boot p a b 1=b := ThreadPair.inputs a b

theorem isolated (p : Row) (a b c d : Bool) (j : Int) (u : j≠5) (v : j≠1) :
    boot p a b j=boot p c d j := by
  simp only [boot,ThreadPair.independent a b c d j u v]

theorem blank (p : Row) (a b : Bool) (j : Int) (h : 12≤j) : boot p a b j=false := by
  rw [boot,if_neg (by omega),ThreadPair.blank a b j h]

end Rule30.MovingReel.Pocket
