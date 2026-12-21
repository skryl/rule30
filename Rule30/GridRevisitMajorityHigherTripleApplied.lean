import Rule30.GridRevisitMajorityHigherTripleProgram
import Rule30.GridRevisitMajorityHigherTripleRelay

/-!
The weighted board supplies both the instruction choice and the
operand. In a separate version the last retained memory cell is the
third cell of the trigger triple. The next operand is then precisely
a fresh raw pin. In either version the stationary chain continues
indefinitely without modifying the trajectory.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep.Patch
open RingScan (Tape)
open Wire.Head (lag)
open Triple (Cross repair extra result whenAt alter output argument)
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {w : List Nat} {a v : Tape} {k m s l j : Nat}

theorem switched (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+2≤l)
    (s : Nat) (v : Tape) :
    let x := extended w l a s v
    let t := fireTime w a k
    let u := station w k
    let y := repair x t (whereAt w a k) (Triple.originalBit (index k) false)
    let q := run x (u+1)
    let z := run y (u-t+1)
    (Triple.keep q 0=(!Triple.keep z 0)) ∧
      run x (u+2) 0=(Triple.feed q 0 ^^ (Triple.keep q 0 && q 0)) ∧
      (Rule30.step q 0 ^^ Rule30.step (Triple.put q 0 (!q 0)) 0 ^^
        Rule30.step z 0 ^^ Rule30.step (Triple.put z 0 (!z 0)) 0)=true :=
  (arrivalAt b h r s v).switch 0

theorem higher (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+3≤l)
    (s : Nat) (v : Tape) :
    let x := extended w l a s v
    let t := fireTime w a k
    let u := station w k
    let p := whereAt w a k
    let c := Triple.originalBit (index k) false
    let y := extra x (arrival w a) u t
    run x (arrival w a) (↑(arrival w a)-↑u-3)=memoryAt w a (index k+3) ∧
    Cross (run x (u+1)) (run (repair x t p c) (u-t+1))
      (run y (u-t+1)) (run (Triple.put y p c) (u-t+1)) 0 := by
  refine ⟨?_,(arrivalAt b h (show index k+2≤l by omega) s v).cross
    (s:=arrival w a) (by unfold fireTime;omega) 0⟩
  dsimp only
  rw [extended,Triple.unchanged _ _ _ _ _ _ (by unfold station nextRay;omega),
    show ↑(arrival w a)-↑(station w k)-3=entry w a-1-↑(index k+3:Nat) by
      unfold station entry place;omega]
  exact delivered b r

theorem literal (b : a 0=false) (h : value w a=power k (2*m+1))
    (l : 0<s) (v : Tape) :
    let x := extended w (index k+2) a s v
    let z := extended w (index k+2) a s (alter v 0)
    let t := fireTime w a k
    let u := station w k
    let p := whereAt w a k
    let c := Triple.originalBit (index k) false
    x (-↑(u+3:Nat))=v 0 ∧
    Cross (run x (u+1)) (run (repair x t p c) (u-t+1))
      (run z (u+1)) (run (repair z t p c) (u-t+1)) 0 := by
  let d := index k+2
  let x := extended w d a s v
  let z := extended w d a s (alter v 0)
  let t := fireTime w a k
  let u := station w k
  let p := whereAt w a k
  have e : u+3=nextRay w d+0 := by unfold u station nextRay d;omega
  have g := arrivalAt b h (l:=d) (Nat.le_refl _) s v
  have r : Rightmost (run x t) (run z t) (p-3) := by
    have f := (Triple.literal (board w d a) (nextRay w d) v l).after t
    rw [←e,show -↑(u+3:Nat)+↑t=p-3 by
      have a : p=↑t-↑u := g.coordinate
      omega] at f
    exact f
  have f := (g.cut r).after (u-t+1)
  have a : p=↑t-↑u := g.coordinate
  have d : t≤u := g.ready
  rw [show p-1+↑(u-t+1:Nat)=0 by omega] at f
  refine ⟨?_,?_⟩
  · change x (-↑(u+3:Nat))=v 0
    rw [e]
    exact operand _ _ _ _ l
  rw [←run_add,←run_add,show t+(u-t+1)=u+1 by omega] at f
  exact f

theorem chain (w : List Nat) (a v : Tape) (l : index k+2≤j) {i : Nat} (e : 2*i+1<s) :
    let x := extended w j a s v
    let u := station w k+1
    ∃t r,2*i≤r ∧ r≤2*i+1 ∧
      let z := extended w j a s (alter v r)
      whenAt x u (t+1)=nextRay w j+r ∧ whenAt z u (t+1)=nextRay w j+r ∧
      (∀t<nextRay w j+r,run x t 0=run z t 0) ∧
      argument x u t≠argument z u t ∧ output x u t≠output z u t :=
  Triple.instructions (board w j a) v (by unfold station nextRay;omega) e

end Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep.Patch
