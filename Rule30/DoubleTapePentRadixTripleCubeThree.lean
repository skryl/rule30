import Rule30.DoubleTapePentRadixTripleCubeExample

/-! A single encoding of all eight simultaneous settings. The second
and third physical input bits lie in a prepared five-cell packet. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
open Tag (original)

theorem clear (j k : Bool) {n : Nat} (l : 5≤n) : (payload j k).testBit n=false := by
  have h : payload j k<2^5 := by cases j <;> cases k <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) l))

theorem physical (h j k : Bool) (z : Int) :
    raw h j k z=if z=4289 then h else if z=4292 then j else if z=4293 then k
      else raw false false false z := by
  by_cases l : z<4290
  · simp only [raw,if_pos l,Tag.Head.first,changed,Hub.replace]
    by_cases u : z=4289
    · simp [u]
    simp [u,show z≠4292 by omega,show z≠4293 by omega]
  rw [raw,raw,if_neg l,if_neg l,if_neg (show z≠4289 by omega)]
  by_cases w : z≥4295
  · rw [clear j k (by omega),clear false false (by omega)]
    simp [show z≠4292 by omega,show z≠4293 by omega]
  have q : ∀u v : Bool,∀n : Fin 5,(payload u v).testBit n.val=
      if n.val=2 then u else if n.val=3 then v else (payload false false).testBit n.val :=
    by decide +kernel
  have t := q j k ⟨(z-4290).toNat,by omega⟩
  simpa only [show (z-4290).toNat=2 ↔ z=4292 by omega,
    show (z-4290).toNat=3 ↔ z=4293 by omega] using t

theorem support (h j k h' j' k' : Bool) (z : Int) :
    raw h j k z≠raw h' j' k' z ↔
      (z=4289 ∧ h≠h') ∨ (z=4292 ∧ j≠j') ∨ (z=4293 ∧ k≠k') := by
  rw [physical h j k,physical h' j' k']
  by_cases l : z=4289
  · simp [l]
  by_cases v : z=4292
  · simp [v]
  by_cases t : z=4293 <;> simp [l,v,t]

theorem shared : ∃e : Encoding,∀h j k,e.row [h,j,k]=raw h j k := by
  let f := fun w : List Bool =>
    raw (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false)
  have u : ∃e : Encoding,∀w,e.row w=f w := by
    apply Cube.fixed (t:=60242)
    · intro w z l
      simp [f,raw,Tag.Head.first,changed,Hub.replace,show z<4290 by omega,show z≠4289 by omega]
    intro w z l
    simp only [f,raw,if_neg (show ¬z<4290 by omega)]
    exact clear _ _ (by omega)
  obtain ⟨e,r⟩ := u
  exact ⟨e,fun _ _ _ => r _⟩

theorem unique (h j k h' j' k' : Bool) (e : decoded h j k=decoded h' j' k') :
    h=h' ∧ j=j' ∧ k=k' := by
  revert e
  decide +revert +kernel

theorem experiment :
    ∃e : Encoding,
      (∀h j k h' j' k' z,e.row [h,j,k] z≠e.row [h',j',k'] z ↔
        (z=4289 ∧ h≠h') ∨ (z=4292 ∧ j≠j') ∨ (z=4293 ∧ k≠k')) ∧
      ∀h j k,let x := e.row [h,j,k]
        Flow x h k (j ^^ (!k)) (h ^^ k) (j ^^ (!k)) ((h ^^ k) && (j ^^ k)) ∧
        Outcome x (h ^^ k) (j ^^ (!k)) ∧
        Tag.Loaded (returned x) (if (h ^^ k) && (j ^^ k) then 0 else 3) := by
  obtain ⟨e,r⟩ := shared
  refine ⟨e,fun h j k h' j' k' z => ?_,fun h j k => ?_⟩
  · rw [r,r,support]
  rw [r]
  exact ⟨gate h j k,
    outcome (Entry.flow (h:=h) (b:=k) (c:=j ^^ (!k)) (start h j k) (head h j k)),
    (gate h j k).restart⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
