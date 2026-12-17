import Rule30.TrackPairReadSingleAlign

/-! An isolated high two ticks before the trial. The pause at T−3
puts this word outside the one-ray language. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins plan)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem openTable (a b c d e f g h : Bool) :
    let l := localRule
    let m := l a b c
    let n := l b c d
    let o := l c d e
    let q := l d e f
    let r := l e f g
    let s := l f g h
    m=true → l m n o=true → l n o q=true → l o q r=true → l q r s=true → a=false := by
  decide +revert +kernel

theorem atHigh (a : Begins p) (g : valid p e) (h : wins p w e) (r : Int)
    (v : tape p w e r=true) (l : ray p e-1≤r) (u : r+3<0) :
    frame ((Queue.code p).row w) (date p e-4) r=false := by
  let b (i : Nat) := frame ((Queue.code p).row w) (date p e-4) (r+↑i)
  let c (i : Nat) := tape p w e (r+↑i)
  have o := room p e
  have update (j : Nat) : c j=localRule (b j) (b (j+1)) (b (j+2)) := by
    unfold b c tape
    rw [show date p e-3=date p e-4+1 by omega,TrackFlag.Walk.update,
      show r+↑j+1=r+↑(j+1:Nat) by omega,show r+↑j+2=r+↑(j+2:Nat) by omega]
  have y (j : Nat) (l : j≤3) :
      localRule (c j) (c (j+1)) (c (j+2))=true := by
    unfold c
    rw [show r+↑(j+1:Nat)=r+↑j+1 by omega,show r+↑(j+2:Nat)=r+↑j+2 by omega]
    exact previous a g h _ (by omega) (by omega)
  have z : c 0=true := by simpa [c] using v
  have y₀ := y 0 (by decide)
  have y₁ := y 1 (by decide)
  have y₂ := y 2 (by decide)
  have y₃ := y 3 (by decide)
  simp only [update] at z y₀ y₁ y₂ y₃
  have t := openTable (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) z y₀ y₁ y₂ y₃
  simpa [b] using t

theorem atFour (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (ray p e)=true) :
    frame ((Queue.code p).row w) (date p e-4) (ray p e)=false := by
  exact atHigh a g h _ v (by omega) (by unfold ray depth span;omega)

theorem quiet (g : valid p e) (h : wins p w e) (t : Nat)
    (l : date p e≤t) (b : t≤finish p e) : view p ((Queue.code p).row w) t=false := by
  rw [atRay (through g (by omega) (by omega))]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  apply TrackFlag.Walk.before
  intro i a y
  rw [reset g h i a,frame]
  apply ((panel p).e.start.after 1).2
  change _<(0:Int)-_
  unfold finish at b
  unfold ray depth at y
  omega

theorem openMark (a : Begins p) (g : valid p e) (h : wins p w e)
    (v : tape p w e (ray p e)=true) :
    mark (view p ((Queue.code p).row w)) (date p e-2) := by
  have b := room p e
  have u : date p e≤finish p e := Nat.le_add_right ..
  have x := previous a g h (ray p e-1) (by omega) (by unfold ray;omega)
  rw [Int.sub_add_cancel,v] at x
  have y : tape p w e (ray p e-1)=false := by simpa [localRule] using x
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [show date p e-2-2=date p e-4 by omega,atRay (before ..)]
    exact atFour a g h v
  · rw [show date p e-2-1=date p e-3 by omega,atRay (through g (by omega) (by omega))]
    exact y
  · rw [atRay (through g (by omega) (by omega)),show date p e-2=date p e-3+1 by omega,
      TrackFlag.Walk.update]
    exact previous a g h _ (by omega) (by unfold ray;omega)
  · rw [show date p e-2+1=date p e-1 by omega,atRay (through g (by omega) (by omega)),
      seed g h _ (by omega),TrackFlag.Walk.west _ _ (by unfold ray;omega)]
  rw [Nat.sub_add_cancel (by omega : 2≤date p e)]
  exact quiet g h _ (by omega) u

end Rule30.TrackPairRead.Single
