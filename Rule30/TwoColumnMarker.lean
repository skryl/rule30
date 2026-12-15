import Rule30.TwoColumn
import Rule30.Packet
import Rule30.RecurrentRun
import Rule30.CompassBellApertureLock

/-!
Nine highs followed by two lows on one time column are exactly
one fixed eleven-cell spatial pattern. The ninth high shields the
final comparison from all possible right continuations.
-/
namespace Rule30.Two.Column
open Packet Plan.Packed

def detector : Detector :=
  ⟨-10,List.ofFn fun i : Fin 11 => (1367:Nat).testBit i.val,by decide⟩

theorem fires (x : Row) : detector.fires x ↔ Has x (-10) 11 1367 := by
  simp only [detector,Detector.fires,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,Has]
  exact ⟨fun g i l => (g ⟨i,l⟩).symm,fun g i => (g i.val i.isLt).symm⟩

def streak (x : Row) := (∀ t<9, run x t 0=true) ∧ run x 9 0=false ∧ run x 10 0=false

private theorem top {x : Row} {n z : Nat} (h : Has x (-(n:Int)) (n+1) z) :
    x 0=z.testBit n := by simpa only [show -(n:Int)+n=0 by omega] using (h n (by omega)).symm

private theorem shorter {x : Row} {n z : Nat}
    (h : Has x (-↑(n+1:Nat)) (n+1+1) z) (a : z.testBit (n+1)=true) :
    Has (Rule30.step x) (-(n:Int)) (n+1) (update 1 z) := by
  intro i hi
  have e := update_bit (L:=1) (i:=i) (j:=0) z
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at e
  rw [e,Rule30.step,h i (by omega),show -↑(n+1:Nat)+(i:Int)= -↑n+i-1 by omega]
  by_cases g : i=n
  · subst i
    rw [a,show -(n:Int)+n=0 by omega,top h,a]
    simp [localRule]
  rw [h (i+1) (by omega),h (i+2) (by omega),
    show -↑(n+1:Nat)+↑(i+1:Nat)= -(n:Int)+i by omega,
    show -↑(n+1:Nat)+↑(i+2:Nat)= -(n:Int)+i+1 by omega]

private theorem last {x : Row} (g : ∀ t<9, run x t 0=true) :
    run x 9 1=false := by
  let y : Row := fun i => x (i-(-1))
  have a : ∀ t<9, run y (0+t) (-1)=true := by
    intro t l
    simpa only [y,Recurrent.translate,Int.sub_self,Nat.zero_add] using g t l
  have z := (Rotor.Front.Pair.Compass.Bell.Aperture.forced y 0 a).1
  unfold y at z
  rw [Recurrent.translate] at z
  exact z

private theorem forward {x : Row} (h : Has x (-10) 11 1367) : streak x := by
  have a := shorter (n:=9) h (by decide)
  have b := shorter (n:=8) a (by decide)
  have c := shorter (n:=7) b (by decide)
  have d := shorter (n:=6) c (by decide)
  have e := shorter (n:=5) d (by decide)
  have f := shorter (n:=4) e (by decide)
  have g := shorter (n:=3) f (by decide)
  have u := shorter (n:=2) g (by decide)
  have v := shorter (n:=1) u (by decide)
  have q : ∀ t<9, run x t 0=true := by
    rintro (_|_|_|_|_|_|_|_|_|t) l
    · exact top (n:=10) h
    · exact top a
    · exact top b
    · exact top c
    · exact top d
    · exact top e
    · exact top f
    · exact top g
    · exact top u
    omega
  have m : run x 9 0=false := top v
  have r : run x 9 (-1)=false := (v 0 (by decide)).symm
  refine ⟨q,m,?_⟩
  change localRule (run x 9 (-1)) (run x 9 0) (run x 9 1)=false
  rw [r,m,last q];rfl

theorem recognize (x : Row) : detector.fires x ↔ streak x := by
  rw [fires]
  refine ⟨forward,fun g => ?_⟩
  let y : Row := fun i => if i≤0 then (1367:Nat).testBit (i+10).toNat else x i
  have w : Has y (-10) 11 1367 := by
    intro i l
    rw [show y (-10+i)=_ from if_pos (by omega : (-10:Int)+i≤0),
      show ((-10:Int)+i+10).toNat=i by omega]
  have a := forward w
  have t : ∀ j<11, run y j 0=run x j 0 := by
    intro j l
    by_cases z : j<9
    · exact (a.1 _ z).trans (g.1 _ z).symm
    rcases (show j=9 ∨ j=10 by omega) with rfl|rfl
    · exact a.2.1.trans g.2.1.symm
    exact a.2.2.trans g.2.2.symm
  exact fun i l => (w i l).trans (west (fun j e => if_neg (by omega)) t _ (by omega))

end Rule30.Two.Column
