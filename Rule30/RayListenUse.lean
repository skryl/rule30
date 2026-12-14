import Rule30.RayListenRun

/-!
A sensitivity test for the physical write. In a separate comparison
run reverse just Z after a gate. The source and the time of the next
gate are unchanged. W first differs one tick after that next gate.
-/
namespace Rule30.Listen
open Ruler (frame)

def reverseAt (x : Row) (j : Int) (t : Nat) : Row :=
  fun i => if i=j-1 then !(frame x t i) else frame x t i

theorem different (x : Row) (j : Int) (t u : Nat) :
    Rightmost (frame (reverseAt x j t) u) (frame x (t+u)) (j-1) := by
  rw [Ruler.add]
  apply Ruler.front
  exact ⟨by simp [reverseAt],fun i hi => by simp [reverseAt,show i≠j-1 by omega]⟩

variable {x : Row} {j : Int} {t n p : Nat}

/-- Each occurrence has the stated causal property, including
consecutive visits with no intervening tick. -/
theorem Visit.effect (v : Visit x j t n) :
    let y := reverseAt x j (t+1)
    Closed y j 0 n ∧ Available y j n ∧
      (∀ i≤n, frame y i (j-2)=frame x (t+1+i) (j-2)) ∧
      frame y (n+1) (j-2)= !frame x (t+1+n+1) (j-2) := by
  let y := reverseAt x j (t+1)
  have source (i : Nat) : frame y i j=frame x (t+1+i) j :=
    (different x j (t+1) i).2 _ (by omega)
  have closed : Closed y j 0 n := by
    intro i h
    rw [Nat.zero_add,source]
    exact v.between i h
  have next : Available y j n := (source n).trans v.next
  have agree (i : Nat) (hi : i≤n) : frame y i (j-2)=frame x (t+1+i) (j-2) := by
    have a : Closed x j (t+1) i := fun k l => v.between k (by omega)
    have b : Closed y j 0 i := fun k l => closed k (by omega)
    have e := congrArg Prod.snd b.hold
    have f := congrArg Prod.snd a.hold
    simp only [waitFor,data,Nat.zero_add,Ruler.origin] at e f
    rw [e,f]
    simp [y,reverseAt,show j-2≠j-1 by omega]
  refine ⟨closed,next,agree,?_⟩
  change frame y (n+1) _ = _
  have z : record y j n ≠ record x j (t+1+n) := (different x j (t+1) n).1
  have low := v.next
  unfold Available at low next
  rw [cell,cell,agree n (Nat.le_refl _),low,next,Bool.or_false,Bool.or_false]
  exact (show ∀ a b c : Bool, b≠c → (a ^^ b)= !(a ^^ c) by decide) _ _ _ z

theorem Clock.uses (h : Clock x j p) (b i : Nat) :
    let t := start x j p b i
    let n := gap x j p t
    let y := reverseAt x j (t+1)
    Closed y j 0 n ∧ Available y j n ∧
      (∀ k≤n, frame y k (j-2)=frame x (t+1+k) (j-2)) ∧
      frame y (n+1) (j-2)= !frame x (start x j p b (i+1)+1) (j-2) :=
  (h.schedule b i).2.2.1.effect

end Rule30.Listen
