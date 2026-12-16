import Rule30.PentaTollSwiftRepeatPath
import Rule30.PentaTollSwiftBootShortFixed

/-! An unedited orbit and an input-independent periodic path.
The path reads one raw bit at every tick. Only the final comparison
to a two-counter source uses the unresolved return hypothesis. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
open DoubleRelay.Bobbin
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem restored (w : List Token) : Guard.Restores (armed w) wall ticks := by
  intro k i l
  rw [restart,←run_add,ticks,Nat.mul_assoc,←Nat.mul_add]
  let r := n w+Nine.fixed.period*k
  have d := align w
  have u := Nine.fixed.aligned
  have b : r=Nine.fixed.period*(w.length+k) := by rw [Nat.mul_add];rfl
  have q : r=3*(groups w+Nine.fixed.period/3*k) := by
    rw [Nat.mul_add,←d,←Nat.mul_assoc,show 3*(Nine.fixed.period/3)=Nine.fixed.period by omega]
  have t : supply cards (menu w) r=supply cards echo 0 := by
    apply sameSupply (by omega)
    · intro j
      have a (m : Nat) : cards (j+Nine.fixed.period*m)=cards j := by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic.2.2,ih]
      rw [b,Nat.add_comm _ j,Nat.zero_add,a]
    intro j
    rw [show (r+j)/3=j/3+groups w+Nine.fixed.period/3*k by omega,
      menu,if_neg (by omega),repeats,groups,repeats,Nat.zero_add]
  rw [wall,row,if_pos l,←t]
  exact ((loaded w).live r).base i l

theorem watchArmed (w : List Token) : Eye.Watch (armed w)
    (fun k => launch (board w) cards (menu w) (2*n w+k)) := by
  constructor
  intro k
  rw [restart,←run_add,show length*n w+depart k=depart (2*n w+k) by
    unfold length depart period;omega]
  exact (loaded w).watch.starts _

def watchPath (t : Nat) := Guard.path wall ticks t

theorem long : 20000≤ticks := by
  have := Nine.fixed.pos
  unfold ticks length
  omega

theorem periodicPath (t : Nat) : watchPath (t+ticks)=watchPath t :=
  Guard.cycle wall (by unfold ticks length;omega) t

theorem pathBound (t : Nat) : -4*(ticks:Int)≤watchPath t ∧ watchPath t<0 :=
  Guard.bound (watchArmed []) (restored []) long _

theorem pathFires (w : List Token) (t : Nat) :
    run (armed w) t (watchPath t)=false ↔ ∃u,t=u+326 ∧ plate.fires (run (armed w) u) :=
  Guard.reports (watchArmed w) (restored w) long _

theorem oneBit (p : Two.CM.Table) (σ : Two.CM.State)
    (h : Match (encode p σ) (armed (encode p σ))) :
    let x := setup.row (patch (encode p σ))
    ((∃t,run x t (watchPath t)=false) ↔ Two.CM.Terminates p σ) ∧
    ((∀a,∃t,a≤t ∧ run x t (watchPath t)=false) ↔ Two.CM.Terminates p σ) := by
  let w := encode p σ
  obtain ⟨_,_,event,recurs⟩ := fixedStation p σ h
  have sound : (∃t,run (armed w) t (watchPath t)=false) → Two.CM.Terminates p σ := by
    rintro ⟨t,r⟩
    obtain ⟨u,_,b⟩ := (pathFires w t).mp r
    exact event.mp ⟨u,b⟩
  have late : Two.CM.Terminates p σ → ∀a,∃t,a≤t ∧ run (armed w) t (watchPath t)=false := by
    intro e a
    obtain ⟨u,l,b⟩ := recurs.mpr e a
    exact ⟨u+326,by omega,(pathFires w _).mpr ⟨u,rfl,(detector w u).mp b⟩⟩
  have once : (∀a,∃t,a≤t ∧ run (armed w) t (watchPath t)=false) →
      ∃t,run (armed w) t (watchPath t)=false := by
    intro g
    obtain ⟨t,_,b⟩ := g 0
    exact ⟨t,b⟩
  exact ⟨⟨sound,once ∘ late⟩,⟨sound ∘ once,late⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
