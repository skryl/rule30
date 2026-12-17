import Rule30.GridProductPrefix

/-!
Coverage over literal inputs. All 8^n raw input prefixes give
distinct words of n operations, including the side bit, and exhaust
them. This is a property of the whole class of raw inputs. No inverse
table or prescribed sequence is needed for a run.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)

theorem vary (m : Nat) (p : Data) (w : Digits) (j k : Nat) (b : Bool) :
    ∃ v : Digits,(∀ z,z≠3*j+k → v z=w z) ∧
      (∀ i> -(↑k:Int),rowAt m p v j i=rowAt m p w j i) ∧ rowAt m p v j (-↑k)=b := by
  by_cases e : rowAt m p w j (-↑k)=b
  · exact ⟨w,fun _ _ => rfl,fun _ _ => rfl,e⟩
  let v := Wire.Head.flip w (3*j+k)
  have d : Rightmost (rowAt m p w j) (rowAt m p v j) (-↑k) :=
    enters m p (t:=3*j) (k:=k) (Wire.Head.flipped _ _)
  refine ⟨v,?_,fun i l => (d.2 i l).symm,?_⟩
  · intro z g
    simp [v,Wire.Head.flip,g]
  exact (show ∀ a b c : Bool,a≠b → a≠c → b=c by decide) _ _ _ d.1 e

theorem covers (m : Nat) (p : Data) (w : Digits) (j : Nat) (q : Instruction) :
    ∃ v : Digits,Same w v (3*j) ∧
      (∀ k≥3*(j+1),v k=w k) ∧ instruction m p v j=q := by
  let x := rowAt m p w j
  let z := encode (x 2) (x 3 || x 4) q
  obtain ⟨u,a,g,r⟩ := vary m p w j 0 z.b
  obtain ⟨s,b,h,t⟩ := vary m p u j 1 z.c
  obtain ⟨v,c,f,l⟩ := vary m p s j 2 z.d
  refine ⟨v,?_,?_,?_⟩
  · intro k y
    rw [c _ (by omega),b _ (by omega),a _ (by omega)]
  · intro k y
    rw [c _ (by omega),b _ (by omega),a _ (by omega)]
  have e (i : Int) (l : 1≤i) : rowAt m p v j i=x i :=
    (f _ (by omega)).trans ((h _ (by omega)).trans (g _ (by omega)))
  have d0 : rowAt m p v j 0=z.b :=
    (f _ (by decide)).trans ((h _ (by decide)).trans r)
  have d1 : rowAt m p v j (-1)=z.c := (f _ (by decide)).trans t
  have d2 : rowAt m p v j (-2)=z.d := l
  rw [instruction,op,e _ (by decide),e _ (by decide),e _ (by decide),d0,d1,d2]
  exact decode_encode _ _ _

/-- Every instruction word occurs on exactly one prefix of the
right length. The unused suffix is arbitrary. -/
theorem complete (m : Nat) (p : Data) (z : Digits) (n : Nat) (q : Nat → Instruction) :
    ∃ w : Digits,(∀ i≥3*n,w i=z i) ∧
      ∀ v : Digits,(∀ j<n,instruction m p v j=q j) ↔ Same v w (3*n) := by
  have f (k : Nat) : ∃ w : Digits,(∀ i≥3*k,w i=z i) ∧ ∀ j<k,instruction m p w j=q j := by
    induction k with
    | zero => exact ⟨z,fun _ _ => rfl,fun _ l => by omega⟩
    | succ k ih =>
      obtain ⟨w,c,h⟩ := ih
      obtain ⟨v,r,e,g⟩ := covers m p w k (q k)
      refine ⟨v,fun i l => (e i l).trans (c _ (by omega)),?_⟩
      intro j l
      by_cases d : j=k
      · rw [d,g]
      exact ((injection m p w v k).mpr r j (by omega)).symm.trans (h j (by omega))
  obtain ⟨w,g,h⟩ := f n
  refine ⟨w,g,?_⟩
  intro v
  rw [←injection m p v w n]
  exact ⟨fun a j l => (a j l).trans (h j l).symm,
    fun a j l => (a j l).trans (h j l)⟩

end Rule30.Grid.Product
