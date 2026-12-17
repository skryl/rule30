import Rule30.PentaTollSwiftWakeCompact

/-! One more input bit changes exactly the next payload bit without
changing any earlier output. Consequently every word of the given
length is transported. This property follows from left permutivity. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Compact
set_option Elab.async false

private theorem prior (q b : Bool) (w : List Bool) (c : Bool) (i : Int)
    (l : -↑w.length≤i) : row q b (w++[c]) i=row q b w i := by
  rw [row,row]
  split
  · rw [Line.bit,List.getElem?_append_left (by omega),Line.bit]
  rfl

theorem earlier (q b : Bool) (w : List Bool) (c : Bool) (j : Nat) (l : j<w.length) :
    run (row q b (w++[c])) (6+j) 5=run (row q b w) (6+j) 5 :=
  light_cone (fun i u _ => prior q b w c i (by omega))

theorem last (q b : Bool) (w : List Bool) :
    run (row q b (w++[false])) (6+w.length) 5≠run (row q b (w++[true])) (6+w.length) 5 := by
  let j := (-1:Int)-↑w.length
  have a : Rightmost (row q b (w++[false])) (row q b (w++[true])) j := by
    constructor
    · rw [row,row,if_pos (by unfold j;omega),if_pos (by unfold j;omega),Line.bit,Line.bit,
        show (-1-j).toNat=w.length by unfold j;omega,
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),Nat.sub_self]
      decide
    intro i l
    exact (prior q b w false _ (by unfold j at l;omega)).trans
      (prior q b w true _ (by unfold j at l;omega)).symm
  have g := (a.after (6+w.length)).1
  rw [show j+↑(6+w.length:Nat)=5 by unfold j;omega] at g
  exact g

theorem payload (q b : Bool) (n : Nat) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ m j,j<n → wire q b w m j=f j := by
  have pick (k : Nat) : ∃ w : List Bool,w.length=k ∧
      ∀ j,j<k → run (row q b w) (6+j) 5=f j := by
    induction k with
    | zero => exact ⟨[],rfl,fun j l => by omega⟩
    | succ k ih =>
      obtain ⟨w,l,g⟩ := ih
      have sel : ∃ c,run (row q b (w++[c])) (6+k) 5=f k := by
        by_cases z : run (row q b (w++[false])) (6+k) 5=f k
        · exact ⟨false,z⟩
        have a := last q b w
        rw [l] at a
        exact ⟨true,(show ∀ p d e : Bool,p≠d → p≠e → d=e by decide) _ _ _ a z⟩
      obtain ⟨c,v⟩ := sel
      refine ⟨w++[c],by simp [l],?_⟩
      intro j e
      by_cases z : j=k
      · subst j;exact v
      exact (earlier q b w c j (by omega)).trans (g _ (by omega))
  obtain ⟨w,e,v⟩ := pick n
  exact ⟨w,e,fun m j l => (copy q b (w:=w) (j:=j) (by omega) m).trans (v j l)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Compact
