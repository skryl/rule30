import Rule30.DoubleRelayWatchColumnHistory

/-!
One cell at the zero contact changes the full row into the other
legal Y instruction with both counters unchanged. The diagnostic
column includes all earlier ticks and the crossing pair.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Recurrent

theorem Blank.unique {x y : Row} (a : Blank x) (b : Blank y) {t : Nat}
    (h : Rule30.run x t=Rule30.run y t) : x=y := by
  obtain ⟨u,f⟩ := a
  obtain ⟨v,g⟩ := b
  funext i
  induction e : (max u v-i).toNat using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases z : max u v≤i
    · rw [f _ (by omega),g _ (by omega)]
    have r := Routing.Op.edge x y t (i+t) (fun k hk => ih _ (by omega) k rfl)
    rw [h,Int.add_sub_cancel] at r
    simpa using r.symm

theorem send {x : Row} {j : Int} (l : x (j-1)=true) (r : x (j+1)=true) :
    run (toggle x j) 1=toggle (run x 1) (j+1) := by
  funext i
  change localRule (toggle x j (i-1)) (toggle x j i) (toggle x j (i+1))=_
  by_cases a : i=j+1
  · rw [a,toggle,Int.add_sub_cancel,if_pos rfl,toggle,if_neg (by omega),
      toggle,if_neg (by omega),toggle,if_pos rfl]
    change localRule _ _ _=(!localRule (x (j+1-1)) (x (j+1)) (x (j+1+1)))
    rw [Int.add_sub_cancel,r];cases x j <;> rfl
  rw [toggle,if_neg (by omega),toggle,toggle,toggle,if_neg a]
  change localRule _ _ _=localRule (x (i-1)) (x i) (x (i+1))
  by_cases b : i=j
  · subst i
    rw [if_pos rfl,if_neg (by omega),r]
    simp [localRule]
  rw [if_neg b]
  by_cases e : i+1=j
  · rw [if_pos e,show i=j-1 by omega,l]
    simp [localRule]
  rw [if_neg e]

namespace Rig
variable (c : Rig) (a : Nat) (q : Bool)

theorem clear : 29≤c.site := by
  have := pinLarge c.age
  unfold site center;omega

theorem invert : toggle (c.board a q 0) c.site=c.board a (!q) 0 := by
  funext i
  rw [toggle]
  unfold board
  rw [raw,raw,SignedRelay.Restore.Orbit.Joint.Machine.Balance.back,
    SignedRelay.Restore.Orbit.Joint.Machine.Balance.back,edge,Int.natCast_zero,Int.sub_zero]
  by_cases h : i=c.site
  · rw [if_pos h,h,Int.sub_self,gate,gate]
  rw [if_neg h,packet,packet,if_neg (by omega : i-c.site≠0),if_neg (by omega : i-c.site≠0)]

theorem inputBlank (y : Nat) : Blank (c.input a y q) := by
  rw [form];exact c.boardBlank ..

theorem switch (w : 0<c.w) : toggle (c.input a 0 q) (c.site-1)=c.input a 0 (!q) := by
  have z : c.input a 0 q (c.site-1-1)=true := by
    rw [form,board,edge,show c.site-1-1-(c.site-↑(0+1:Nat))= -1 by omega,
      preserved _ _ _ _ _ (by unfold band;omega)]
    exact Layout.pre a _ (c:=c.layout) rfl w
  have g : c.input a 0 q (c.site-1+1)=true := by
    rw [Int.sub_add_cancel]
    exact (c.fields a q 0).2.2.2.mpr rfl
  apply Blank.unique ((c.inputBlank a q 0).edit _) (c.inputBlank ..) (t:=1)
  rw [send z g,Int.sub_add_cancel,arrival,arrival,invert]

theorem select (y : Nat) (w : 0<c.w) (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    let x := c.input a y q
    let b := Layout.flip q y
    let e := toggle (run x y) (c.site-1)
    StateAt c (Clock.stage a 0 b) (run x y) ∧ StateAt c (Clock.stage a 0 (!b)) e ∧
    run e 1=c.board a b 0 ∧
    History x y (c.site-1) (b && decide (a=0)) (c.date (y+1)) := by
  have h : run (c.input a y q) y=c.input a 0 (Layout.flip q y) := by
    rw [approach _ _ _ _ _ (Nat.le_refl _),Nat.sub_self]
  have e : toggle (run (c.input a y q) y) (c.site-1)=c.input a 0 (!Layout.flip q y) := by
    rw [h,switch _ _ _ w]
  refine ⟨by rw [h];exact .scan fit (by omega),by rw [e];exact .scan fit (by omega),
    by rw [e,arrival,Bool.not_not],?_⟩
  apply splice (c.feedback a y q fit ok) (by unfold date time;omega) (by have := c.clear;omega)
  rw [e,form,show Layout.flip (!Layout.flip q y) (0+1)=Layout.flip q y by
    cases Layout.flip q y <;> rfl,
    show c.date (y+1)-y=c.date 1 by unfold date time;omega]
  exact c.response a 1 _ fit (by omega)

end Rig
end Rule30.Two.Feedback.Five.Watch.Window
