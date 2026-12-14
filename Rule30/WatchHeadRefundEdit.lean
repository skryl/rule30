import Rule30.WatchHeadRefundReuse

/-!
A diagnostic change of a written one to zero makes the next scan
at the same slot continue past it. All higher rays, including every
earlier decision in this scan, agree. The change is absent from the
ordinary execution. No decoding assumption is made after it.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free train readSlot writeSlot hits visits toggle)
open HeadRates (shift)
open HeadContact (Train probe Reaches)
open Ruler (frame)

variable {x : Row} {r n i : Nat} {s : State}

theorem Machine.redirect (h : Machine x r n s) (e : s.gap=0)
    (p : 0<i) (l : i<free s.slots) :
    let a := frame (shift x r) 46
    let j := (train n).ray i
    let t := (train n).duration i
    let y := frame a t
    let b := frame (toggle y j) (46*2^i-t)
    t≤46*2^i ∧ y j=true ∧ hits n (frame a (46*2^i)) i ∧
      readSlot n b i=false ∧ Reaches b 33 ((train n).distance i+1) ∧
      ∀ k v,j<v → frame (toggle y j) k v=frame y k v := by
  let a := frame (shift x r) 46
  let j := (train n).ray i
  let t := (train n).duration i
  let y := frame a t
  let b := frame (toggle y j) (46*2^i-t)
  obtain ⟨v,_,f,_,z,_⟩ := h.reuse e p l
  have u : y j=true := f
  have q : a=(train n).phase (s.phase+1) := by rw [HeadSlots.one,←h.row.exactRow]
  have w : (train n).Armed i a := by
    change visits n a i at v
    rw [q] at v ⊢
    obtain ⟨m,k⟩ := ((train n).scheduled _ i).1 v
    rw [k];exact (train n).armed _ _
  have hi : ∀ k>j,toggle y j k=y k := by intro k hk;rw [toggle,if_neg (by omega)]
  obtain ⟨d,c⟩ := w.transfer (y:=toggle y j) hi
  have g : readSlot n b i=false := by
    have b0 : toggle y j j=false := by rw [toggle,if_pos rfl,u];rfl
    exact c.trans b0
  refine ⟨((train n).timely i).2.1,u,z,g,?_,fun t k a => HeadSlots.above _ _ _ _ a⟩
  intro k low up
  by_cases last : k=(train n).distance i
  · rw [last];exact g
  exact d.reaches k low (by omega)

theorem Machine.early (h : Machine x r n s) (e : s.gap=0) (l : 1<free s.slots) :
    let y := shift x r
    let w := frame y 50
    let b := frame (toggle w 26) 88
    w 26=true ∧ frame y 141 26=true ∧ frame b 3 26=false ∧
      Reaches b 33 8 ∧
      ∀ k v,26<v → frame (toggle w 26) k v=frame w k v := by
  obtain ⟨_,_,_,u,q,t⟩ := h.redirect e (by decide) l
  rw [Train.duration,(oneRay n).2,(oneRay n).1,←Ruler.add] at u q t
  rw [readSlot,probe,(oneRay n).1,if_neg (by decide)] at u
  have a := h.immediate e l
  have p := a.2.2.1
  exact ⟨p,a.2.2.2.2.2.2.1.trans p,u,q,t⟩

end Rule30.HeadRefund
