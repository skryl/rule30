import Rule30.FlareBeamResult

/-! Classify all 143 phases as constant, direct or inverted, including split from a real contact after startup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

def count (a b : Bool) :=
  ((List.range 143).filter fun p => send p false==a && send p true==b).length

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem cases143 :
    count false true=16 ∧ count true false=15 ∧
    count true true=102 ∧ count false false=10 := by decide +kernel

theorem admitted (p : Fin 143) (w : Base (run x t) a p.val)
    (h : Quiet.Beam x t a b r) (z : 386≤r) (l : 395≤a) (s : ((p.val:Int)-a)%13=12)
    (g : Armed x (site m)) (q : waiting x t) :
    Column.detects x ↔ send p.val b=true := by
  rw [Column.equivalence g,←verdict p w (show Quiet.Beam (run x t) 0 a b r from h) z l s]
  constructor
  · rintro ⟨j,f⟩
    by_cases v : j<t
    · exact False.elim (q _ v f)
    exact ⟨j-t,by rw [←run_add,show t+(j-t)=j by omega];exact f⟩
  rintro ⟨j,f⟩
  exact ⟨t+j,by rw [run_add];exact f⟩

theorem forced (p : Fin 143) (w : Base x a p.val) (h : Quiet.Beam x 0 a b r)
    (z : 386≤r) (l : 395≤a) (s : ((p.val:Int)-a)%13=12)
    (q : ∀i≤a+386,y i=x i) : rings y ↔ rings x := by
  have y1 : Base y a p.val := fun i k => (q i (by omega)).trans (w i k)
  have y2 : Quiet.Beam y 0 a b 386 := by
    refine ⟨(q a (by omega)).trans h.1,?_⟩
    intro i f g
    exact (q i (by omega)).trans (h.2 i f (by omega))
  exact (verdict p y1 y2 (by decide) l s).trans (verdict p w h z l s).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
