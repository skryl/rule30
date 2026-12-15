import Rule30.TwoDuplexSignSource
import Rule30.DoubleTapeCascadeMount

/-!
Put the Y terminal onto a fixed 17-cell stationary alarm. The station
preserves both banks and the policy at their original physical sites.
The only size parameters are the operand widths. A disabled first
command differs from the ordinary installation in one raw cell.
-/
namespace Rule30.Two.Duplex.Signed
open Ruler Rotor.Front.Pair.Compass
open DoubleTape.Direction.Cascade (last)
open DoubleTape.Direction.Cascade.Alarm

def origin (n : Nat) : Int := 200+finish n

def plain (p : Policy) (k l x y : Nat) (q : Bool) :=
  seed (origin (stages k l)) (body p k l x y) q

def watch (p : Policy) (k l x y : Nat) (q : Bool) :=
  mount (plain p k l x y q) (src (stages k l)) (stages k l)

theorem endPoint (n : Nat) : pos (origin n) n=src n := rfl

variable {k l x y : Nat}

theorem top (p : Policy) (k l x y : Nat) (q : Bool) (i : Int)
    (hi : src (stages k l)≤i) : watch p k l x y q i=plain p k l x y q i := by
  rw [watch,mount.upper _ _ _ _ hi,Int.sub_add_cancel]

theorem slot (p : Policy) (k l x y : Nat) (q : Bool) :
    let n := stages k l
    let z := watch p k l x y q
    Ready z (origin n) (body p k l x y) ∧ z (origin n+1)=true ∧ z (origin n)=q := by
  have h := seed.ready (origin (stages k l)) (body p k l x y) q
  refine ⟨Duplex.prepared _ _ ?_,?_,?_⟩
  · intro i lo hi
    rw [size] at lo
    rw [top _ _ _ _ _ _ _ lo,plain,seed,if_neg (by omega),if_neg (by omega)]
  · rw [top _ _ _ _ _ _ _ (by rw [← endPoint];unfold pos;omega)]
    exact h.2.1
  rw [top _ _ _ _ _ _ _ (by rw [← endPoint];unfold pos;omega)]
  exact h.2.2

theorem single (p : Policy) (k l x y : Nat) (i : Int) :
    watch p k l x y true i≠watch p k l x y false i ↔ i=origin (stages k l) := by
  by_cases h : i=origin (stages k l)
  · rw [h,(slot _ _ _ _ _ true).2.2,(slot _ _ _ _ _ false).2.2];simp
  rw [iff_false_intro h,iff_false]
  apply not_not_intro
  by_cases lo : i<src (stages k l)
  · apply mount.lower _ _ i lo
    intro t _ hi
    rw [← endPoint] at hi
    unfold pos at hi
    simp only [plain,seed,if_neg (by omega : t≠origin (stages k l))]
  rw [top _ _ _ _ _ _ _ (by omega),top _ _ _ _ _ _ _ (by omega)]
  simp only [plain,seed,if_neg h]

theorem patch (p : Policy) (k l x y : Nat) (q : Bool) (i : Int) :
    let n := stages k l
    (i<cut n-10*finish n-240 → watch p k l x y q i=stock 0 i) ∧
    (origin n+1<i → watch p k l x y q i=false) := by
  refine ⟨mount.patch _ _ _ _,fun hi => ?_⟩
  rw [top _ _ _ _ _ _ _ (by rw [← endPoint];unfold pos;omega)]
  exact seed.finite _ _ _ _ (Or.inr hi)

theorem runs (p : Policy) (a : space false k x) (s : room l y) (q : Bool) :
    let r := watch p k l x y q
    let i := origin (stages k l)
    let b := q && decide (x=0)
    input false r i k=x ∧ last r i k=b ∧ output false r i k=write false q x ∧
    Result (atTime r k) (pos i k) l y p b := by
  obtain ⟨h,u,b⟩ := slot p k l x y q
  obtain ⟨i,f,d,t,g⟩ := splitBank (ws:=route p l y) a h u b
  rw [failed,Bool.not_false,Bool.and_true] at f
  exact ⟨i,f,d,link s t g f⟩

theorem flag (p : Policy) (a : space false k x) (s : room l y) (q : Bool) :
    let n := stages k l
    let z := atTime (plain p k l x y q) n
    z (src n)=bad y (p (q && decide (x=0))) ∧ z (src n+1)=true := by
  obtain ⟨h,u,b⟩ := seed.ready (origin (stages k l)) (body p k l x y) q
  obtain ⟨_,f,_,t,g⟩ := splitBank (ws:=route p l y) a h u b
  rw [failed,Bool.not_false,Bool.and_true] at f
  exact terminal (link s t g f)

theorem detected (p : Policy) (a : space false k x) (s : room l y) (q : Bool) :
    detector.eventually (watch p k l x y q) ↔ p (q && decide (x=0))=false ∧ y=0 := by
  obtain ⟨b,g⟩ := flag p a s q
  rw [watch,mount.eventually g]
  unfold atTime at b
  simp [b,bad]

theorem quiet (p : Policy) (a : space false k x) (s : room l y) (q : Bool)
    (t : Nat) (lo : t<time (stages k l)) : ¬detector.fires (run (watch p k l x y q) t) :=
  mount.before (flag p a s q).2 t lo

theorem deadline (p : Policy) (a : space false k x) (s : room l y) (q : Bool) :
    detector.fires (run (watch p k l x y q) (time (stages k l))) ↔
      p (q && decide (x=0))=false ∧ y=0 := by
  obtain ⟨b,g⟩ := flag p a s q
  rw [watch,mount.fires g]
  unfold atTime at b
  simp [b,bad]

end Rule30.Two.Duplex.Signed
