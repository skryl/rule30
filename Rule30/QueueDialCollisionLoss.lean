import Rule30.QueueDialCollisionOld

/-! Neither a disabled selector nor a missed date. The two
highs of the earlier 0110 converge, yielding 111 and then 0.
Removing just the second restores the first on its route. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
open Copper.Atlas (bank extend)
open Copper.Dart (Ray)
local notation "dep" => Copper.Atlas.depth
local notation "dist" => Copper.Dart.distance
theorem deep (c : Ray) (w : Word) : w.length≤dep c w := by
  induction w generalizing c with
  | nil => simp
  | cons b w ih =>
    have := (Copper.Dart.range c b).1
    have := ih (Copper.Atlas.extend c b)
    rw [Copper.Atlas.depth,List.length_cons];omega

variable (n : Nat) (b : Bool) (u : Nat)

theorem lowerBound : 5≤width n b := by
  have h := deep sample (record n b)
  rw [record,List.length_cons,List.length_cons,List.length_replicate] at h
  have := large n
  unfold width record;omega

theorem pixel (j : Int) (l : j≤4) :
    run (seed n b u) (early b) (right n b u-j)=(stage n b).x (↑(width n b)-j) := by
  have := lowerBound n b
  rw [right,show anchor n b u+↑(width n b)+↑(early b)-j=
      anchor n b u+(↑(width n b)-j)+↑(early b) by omega,←frame,old _ _ _ _ (by omega),
      show anchor n b u+(↑(width n b)-j)-anchor n b u=↑(width n b)-j by omega,bankRow,
      upper _ _ _ (by omega)]

theorem clean (j : Int) (l : 0<j) (m : j<3) :
    run (seed n b u) (early b) (right n b u-j)=false := by
  rw [pixel _ _ _ _ (by omega)]
  exact strip sample b (b::rest n) j l (by rw [distance];omega)

theorem pad :
    run (seed n b u) (early b) (right n b u-4)=false := by
  rw [pixel _ _ _ _ (by omega)]
  have a : record n b=b::b::false::List.replicate (late n-8) false := by
    rw [record,show late n-7=late n-8+1 by have := large n;omega,List.replicate_succ]
  rw [stage,width,a,bank,Copper.Atlas.depth,distance,
    show (↑(3+dep (Copper.Atlas.extend sample b) (b::false::List.replicate (late n-8) false)):Int)-4=
      ↑(dep (Copper.Atlas.extend sample b) (b::false::List.replicate (late n-8) false))-1 by omega]
  exact foot _ _ _

theorem collide (x : Row) (r : Int) (a c : Bool)
    (z : x (r-4)=false) (p : x (r-3)=c) (q : x (r-2)=false)
    (f : x (r-1)=false) (g : x r=a) :
    run x 1 (r-3)=c ∧ run x 1 (r-2)=c ∧ run x 1 (r-1)=a ∧
    run x 2 (r-2)=(!c && a) := by
  have m : run x 1 (r-3)=c := by
    rw [run,Rule30.step,run,show r-3-1=r-4 by omega,show r-3+1=r-2 by omega,z,p,q]
    cases c <;> rfl
  have h : run x 1 (r-2)=c := by
    rw [run,Rule30.step,run,show r-2-1=r-3 by omega,show r-2+1=r-1 by omega,p,q,f];cases c <;> rfl
  have k : run x 1 (r-1)=a := by
    rw [run,Rule30.step,run,show r-1-1=r-2 by omega,Int.sub_add_cancel,q,f,g];cases a <;> rfl
  refine ⟨m,h,k,?_⟩
  rw [run,Rule30.step,show r-2-1=r-3 by omega,show r-2+1=r-1 by omega,m,h,k]
  cases a <;> cases c <;> rfl

theorem dropped :
    let r := right n b u
    let x := run (seed n b u) (early b)
    run x 1 (r-3)=b ∧ run x 1 (r-2)=b ∧ run x 1 (r-1)=b ∧
    run x 2 (r-2)=false ∧ run (Copper.flip x (r-3)) 2 (r-2)=b := by
  have a := (taps n b u).2.2.1
  have c := (taps n b u).2.2.2
  rw [left] at c
  have z := pad n b u
  have q := clean n b u 2 (by decide) (by decide)
  have f := clean n b u 1 (by decide) (by decide)
  have g := collide _ _ _ _ z c q f a
  have h := collide (Copper.flip (run (seed n b u) (early b)) (right n b u-3))
    (right n b u) b (!b) (by rw [Copper.flip,if_neg (by omega),z])
    (by rw [Copper.flip,if_pos rfl,c]) (by rw [Copper.flip,if_neg (by omega),q])
    (by rw [Copper.flip,if_neg (by omega),f]) (by rw [Copper.flip,if_neg (by omega),a])
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.trans (by cases b <;> rfl),
    h.2.2.2.trans (by cases b <;> rfl)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
