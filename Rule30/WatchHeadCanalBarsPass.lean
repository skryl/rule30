import Rule30.WatchHeadCanalBarsWord

/-! DD ahead of the two arms survives every halving pass.
The first such pass also consumes the two extra U per high flag. -/
namespace Rule30.SparseTag.Square.Bars
open Depth (group arm line core rounds Walk)
open Ratio (half)
open Strike (D)
set_option maxRecDepth 4500

def stage (x : Line) (m n : Nat) := atPhase 0 (stream (x++line m n false))
def remnant (k b : Nat) :=
  [true,false,false,false]++
    stream (pairs b++(arm ((3*half k+1)/2) false++group ((half k+1)/2)))
def lead (k b h : Nat) :=
  Ratio.delay k+7*(4*(core k+1)+2)+14*b*(rounds k+1)+14*h

variable {x y : Line} (f : Pass 0 x 0 y False)
include f

theorem halve (m n : Nat) :
    Pass 0 (x++line (2*m) (2*n) false) 0 (y++line m n false) False := by
  have a : Pass 0 (arm (2*m) false) 7 (arm m false) False :=
    app (Depth.twice m) ((check 0 [D]).iff (by decide +kernel))
  have g : Pass 7 (arm (2*n) true) 0 (arm n true) False := app (Ratio.high n) copy
  exact app f (app a g)

theorem cut (m n : Nat) :
    Pass 0 (x++line (2*m+1) (2*n+1) false) 0 (y++line m n false) False :=
  app f (app (Depth.shrink m false) (Depth.shrink n true))

theorem halveWalk (m n : Nat) :
    Walk (stage x (2*m) (2*n)) (7*(x.length+2*(m+n)+2)) (stage y m n) := by
  have h := Walk.pass (halve f m n)
  rw [lineSize,List.length_append,line,List.length_append,arm,arm,List.length_append,
    List.length_append,Depth.count,Depth.count,List.length_cons,List.length_cons] at h
  rw [show 7*(x.length+2*(m+n)+2)=
    7*(x.length+(2*m+([D]).length+(2*n+[none].length))) by simp;omega]
  exact h

theorem cutWalk (m n : Nat) :
    Walk (stage x (2*m+1) (2*n+1)) (7*(x.length+2*(m+n)+4)) (stage y m n) := by
  have h := Walk.pass (cut f m n)
  rw [lineSize,List.length_append,line,List.length_append,arm,arm,List.length_append,
    List.length_append,Depth.count,Depth.count,List.length_cons,List.length_cons] at h
  rw [show 7*(x.length+2*(m+n)+4)=
    7*(x.length+(2*m+1+([D]).length+(2*n+1+[none].length))) by simp;omega]
  exact h

omit f in
theorem descent (k b h : Nat) {z : Line} (p : Pass 0 z 0 (pairs b) False)
    (l : z.length=2*b+2*h) :
    Walk (stage z (3*(k+1)) (k+1)) (lead k b h) (stage (pairs b) (3*half k+1) (half k)) := by
  induction k using Nat.strongRecOn generalizing z h with
  | ind k ih =>
    by_cases e : k%2=0
    · have t : core k=k ∧ rounds k=0 := by rw [show k=2*(k/2) by omega];exact Depth.even _
      have q : k=2*half k := by unfold half;omega
      rw [show 3*(k+1)=2*(3*half k+1)+1 by omega,
          show k+1=2*half k+1 by omega,
          show lead k b h=7*(z.length+2*(3*half k+1+half k)+4) by
            unfold lead Ratio.delay;rw [t.1,t.2,Nat.mul_one];omega]
      exact cutWalk p _ _
    have a := (Depth.factor (k/2)).1
    have u (m : Nat) (r : core m≤m) :
        lead (2*m+1) b h=7*(z.length+2*(3*(m+1)+(m+1))+2)+lead m b 0 := by
      rw [lead,lead,Ratio.delay,Ratio.delay,(Depth.odd _).1,(Depth.odd _).2,Nat.mul_succ (14*b) (rounds m+1)]
      omega
    have w := ih (k/2) (by omega) 0 (keep b) (by rw [sizePairs];omega)
    have v : k=2*(k/2)+1 := by omega
    have r : half k=half (k/2) := by unfold half;rw [v,(Depth.odd _).1];congr 2;omega
    rw [r,v,u _ a,show 3*(2*(k/2)+1+1)=2*(3*(k/2+1)) by omega,
      show 2*(k/2)+1+1=2*(k/2+1) by omega,show (2*(k/2)+1)/2=k/2 by omega]
    exact (halveWalk p _ _).compose w

omit f in
theorem terminal (k b : Nat) :
    Walk (stage (pairs b) (3*half k+1) (half k))
      (14*(core k+1)+14*b+3) (atPhase 3 (remnant k b)) := by
  have h := Walk.sweep (app (keep b) (Ratio.mixed (3*half k+1) (half k) (by omega))) (token none)
  rw [lineSize,List.length_append,sizePairs,List.length_append,arm,List.length_append,Depth.count,
    Depth.count,List.length_cons,List.length_nil] at h
  have a : core k=2*half k := by unfold half;have := (Depth.factor k).2.1;omega
  rw [stage,line,show arm (half k) true=group (half k)++[Duel.tag true] from rfl,
    ←List.append_assoc _ _ [Duel.tag true],←List.append_assoc _ _ [Duel.tag true],stream_append,
    show stream [Duel.tag true]=token none from rfl,
    show 14*(core k+1)+14*b=7*(2*b+(3*half k+1+(0+1)+half k)) by omega]
  exact h.compose (Strike.third _)

end Rule30.SparseTag.Square.Bars
