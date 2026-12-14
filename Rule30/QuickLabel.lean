import Rule30.QuickSequence

/-!
Two 15-cell patterns select a subset of transfers. Their detection
uses only the current row, with no pass or transfer count.
-/
namespace Rule30.Quick.Label
open Return (phase)

def pattern (b : Bool) : Detector :=
  ⟨-6,[true,false,true,false,true,false,true,true,true,false,b,true,b,!b,!b],by simp⟩

def flag (u : Row) : Bool :=
  phase u && u 1 && u 2 && !u 3 && u 5 && (u 6 == u 4) &&
    (u 7 == !u 4) && (u 8 == !u 4)

theorem fires (b : Bool) (u : Row) : (pattern b).fires u ↔ flag u=true ∧ u 4=b := by
  constructor
  · intro p
    have a : u 4=b := p ⟨10,by simp [pattern]⟩
    refine ⟨?_,a⟩
    simp only [flag,phase,a,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p ⟨0,by simp [pattern]⟩,p ⟨1,by simp [pattern]⟩⟩,p ⟨2,by simp [pattern]⟩⟩,
      p ⟨3,by simp [pattern]⟩⟩,p ⟨4,by simp [pattern]⟩⟩,p ⟨5,by simp [pattern]⟩⟩,p ⟨6,by simp [pattern]⟩⟩,
      p ⟨7,by simp [pattern]⟩⟩,p ⟨8,by simp [pattern]⟩⟩,p ⟨9,by simp [pattern]⟩⟩,p ⟨11,by simp [pattern]⟩⟩,
      p ⟨12,by simp [pattern]⟩⟩,p ⟨13,by simp [pattern]⟩⟩,p ⟨14,by simp [pattern]⟩⟩
  rintro ⟨h,rfl⟩ ⟨j,l⟩
  simp only [flag,phase,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z0,z1⟩,z2⟩,z3⟩,z4⟩,z5⟩,z6⟩,z7⟩,z8⟩,z9⟩,z11⟩,z12⟩,z13⟩,z14⟩ := h
  change j<15 at l
  match j with
  | 0 => exact z0
  | 1 => exact z1
  | 2 => exact z2
  | 3 => exact z3
  | 4 => exact z4
  | 5 => exact z5
  | 6 => exact z6
  | 7 => exact z7
  | 8 => exact z8
  | 9 => exact z9
  | 10 => rfl
  | 11 => exact z11
  | 12 => exact z12
  | 13 => exact z13
  | 14 => exact z14
  | _+15 => omega

theorem subset {u : Row} (h : flag u=true) : Return.seen u=true := by
  simp only [flag,Bool.and_eq_true] at h
  have s := h.1.1.1
  simp [Return.seen,s.1.1.1.1,s.1.1.1.2,s.1.1.2,s.1.2,s.2]

def tag (x : Nat) := (x%256 == 0xd3) || (x%256 == 0x3b)

theorem mark (x : Nat) : flag (row x)=tag x := by
  let y := x%256
  have u : Agree x y 8 := Agree.truncate x 8
  have h : ∀ j : Fin 256, flag (row j.val)=tag j.val := by decide +kernel
  have e := h ⟨y,Nat.mod_lt _ (by decide)⟩
  dsimp only at e
  have s : flag (row x)=flag (row y) := by
    let f (z : Nat) := z.testBit 0 && z.testBit 1 && !z.testBit 2 && z.testBit 4 &&
      (z.testBit 5 == z.testBit 3) && (z.testBit 6 == !z.testBit 3) &&
      (z.testBit 7 == !z.testBit 3)
    change f x=f y
    unfold f
    rw [u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide),
      u 5 (by decide),u 6 (by decide),u 7 (by decide)]
  rw [s,e]
  simp [y,tag]

theorem off (x d : Nat) (p : 0<d) (l : d<8) : flag (state d x)=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have h := subset e
  rw [Return.off _ _ p l] at h;contradiction

theorem port {x : Nat} (r : Ready x) (t : tag x=true) : transfer x=true := by
  rw [←Return.marker r];exact subset (by rw [mark,t])

end Rule30.Quick.Label
