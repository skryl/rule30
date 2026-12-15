import Rule30.CompassQueueFlareCutResult

/-! One differing input cell selects any of the available
report times at a given length. The reference is the productive
unmarked member of the very same family. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
open Bell.Crest.Scan.Relay
open Pulse (Word)

def slot (m i : Nat) : Int := anchor (2*(m+1+i)) + if i=0 then 12 else 13

private theorem nth (m i j : Nat) :
    (parts m i++[decide (m+1≠i)])[j]?=some false ↔ j+1=i ∧ i≤m+1 := by
  by_cases e : j<m
  · rw [List.getElem?_append_left (by rw [partsLength];omega),
      List.getElem?_eq_getElem (by rw [partsLength];omega)]
    simp [parts];omega
  rw [List.getElem?_append_right (by rw [partsLength];omega),partsLength]
  by_cases f : j=m
  · subst j;simp;omega
  rw [List.getElem?_eq_none (by simp;omega)]
  simp;omega

private def pair (m i j : Nat) :=
  Bell.Crest.Scan.Relay.data (stretch (sampleTape m i)) j

private theorem bad (m i j : Nat) :
    ((pair m i j).1 || !(pair m i j).2)=true ↔ j=2*i ∧ i≤m+1 := by
  rw [pair,sampleTape,stretched]
  have r := copied (decide (i=0)) (middle (parts m i)) (decide (m+1≠i)) j
  dsimp only at r
  rw [r,fault]
  have e : ∀ k,Fault (decide (i=0)) (parts m i++[decide (m+1≠i)]) k ↔
      k=i ∧ i≤m+1 := by
    intro k
    cases k
    · simp [Fault];omega
    rw [Fault,nth]
  rw [e]
  omega

private theorem ordinary (m i j : Nat) (l : j≠2*i ∨ m+1<i) :
    pair m i j=(false,true) :=
  Bell.Crest.Scan.Relay.pass (mt (bad m i j).mp (by omega))

private theorem special (m i : Nat) (l : i≤m+1) :
    pair m i (2*i)=if i=0 then (true,true) else (false,false) := by
  have z := (bad m i (2*i)).mpr ⟨rfl,l⟩
  unfold pair Bell.Crest.Scan.Relay.data at z ⊢
  by_cases h : i=0
  · rw [h] at z ⊢
    simp_all
  rw [if_neg h,if_neg (by omega)]
  rw [if_neg (by omega)] at z
  simp_all

private theorem count (m i : Nat) : size (stretch (sampleTape m i))=2*(m+1) := by
  rw [sampleTape,stretched,scale,length,partsLength];omega

private theorem alike (m i : Nat) (l : i≤m+1) (x : Int) (u : x≠slot m i) :
    install.row (sampleTape m i) x=install.row (sampleTape m (m+2)) x := by
  rw [identity,identity,Bell.Crest.Scan.Relay.encoded,Bell.Crest.Scan.Relay.encoded,
    Bell.Crest.Scan.Relay.board,Bell.Crest.Scan.Relay.board,count,count]
  split
  · rw [patternAt,patternAt,count,count]
    let k := (x-anchor (2*(m+1))).toNat/143
    change field (pair m i k).1 (pair m i k).2 (x-anchor (2*(m+1)+k))=
      field (pair m (m+2) k).1 (pair m (m+2) k).2 (x-anchor (2*(m+1)+k))
    rw [ordinary m (m+2) _ (by omega)]
    by_cases e : k=2*i
    · rw [e,special _ _ l,show 2*(m+1)+2*i=2*(m+1+i) by omega]
      unfold slot at u
      split <;> rename_i h
      · rw [if_pos h] at u
        rw [field,field,if_neg (show x-anchor (2*(m+1+i))≠12 by omega),
          if_neg (show x-anchor (2*(m+1+i))≠12 by omega)]
      rw [if_neg h] at u
      rw [field,field,if_neg (show x-anchor (2*(m+1+i))≠13 by omega),
        if_neg (show x-anchor (2*(m+1+i))≠13 by omega)]
    rw [ordinary m i _ (.inl e)]
  rfl

private theorem here (m i v : Nat) (l : i≤m+1) :
    install.row (sampleTape m v) (slot m i)=
      if i=0 then (pair m v (2*i)).1 else (pair m v (2*i)).2 := by
  have e := atSlot (stretch (sampleTape m v)) (2*i) (by rw [count];omega)
  rw [count,show 2*(m+1)+2*i=2*(m+1+i) by omega] at e
  rw [identity,Bell.Crest.Scan.Relay.encoded,slot]
  split
  · exact e.1
  exact e.2

theorem singleCell (m i : Nat) (l : i≤m+1) :
    install.row (sampleTape m i)=Copy.flip (install.row (sampleTape m (m+2))) (slot m i) := by
  funext x
  rw [Copy.flip]
  split
  · subst x
    rw [here _ _ _ l,here _ _ _ l,ordinary _ (m+2) _ (by omega),special _ _ l]
    split <;> rfl
  exact alike _ _ l _ (by assumption)

theorem range (m : Nat) :
    let w := sampleTape m
    (∀ i,(w i).length=3*(m+1)+1) ∧
    (∀ i≤m+1, install.row (w i)=Copy.flip (install.row (w (m+2))) (slot m i) ∧
       (∀ k<m+1+i,Miss (w i) k) ∧ Hit (w i) (m+1+i)) ∧
    (∀ j,Flare.Relay.Active (Flare.Relay.atStep (w (m+2)) j)) ∧
    ¬panel.eventually (install.row (w (m+2))) ∧ ¬rings (install.row (w (m+2))) ∧
    ∀ k,Miss (w (m+2)) k :=
  ⟨sameLength m,fun i l => ⟨singleCell m i l,choice m i l⟩,ongoing m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut.Double
