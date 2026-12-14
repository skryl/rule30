import Rule30.MiniRotate

/-!
A single left background suffices for all program lengths and both
initial operands. The radius of the changed part grows at most
linearly with the list of instructions.
-/
namespace Rule30.Diagonal.Packets.Mini
open Ground (right Sync EqualTo step add)
private theorem decode (x : Row) (i : Int) (h : Sync (right x 1) i) :
    x i=true ∧ x (i+1)=true := by
  have e (a b c d f g : Bool) :
      localRule a b c = false → localRule b c d = false →
      localRule c d f = true → localRule d f g = false → a=true ∧ b=true := by
    decide +revert
  have u (j : Int) : right x 1 j = localRule (x j) (x (j+1)) (x (j+2)) := by
    simpa [right,run] using Ground.step x 0 j
  rw [Sync,u,u,u,u,show i+1+1=i+2 by omega,
      show i+1+2=i+3 by omega,show i+2+1=i+3 by omega,
      show i+3+1=i+2+2 by omega] at h
  exact e _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2


private theorem extend {x y : Row} {i n : Int} (h : EqualTo (right x 1) (right y 1) n)
    (lo : i ≤ n) (a : x i = y i) (b : x (i+1) = y (i+1)) :
    EqualTo x y i := by
  have e (j : Int) (le : j≤n) (c : x (j+1) = y (j+1)) (d : x (j+2) = y (j+2)) :
      x j = y j := by
    have t := h j le
    rw [Ground.step,Ground.step] at t
    simp only [right,run,Int.natCast_zero,Int.add_zero,c,d,localRule,Bool.xor_left_inj] at t
    exact t
  have s (k : Nat) : x (i-k) = y (i-k) ∧ x (i-k+1) = y (i-k+1) := by
    induction k with
    | zero => simp [a,b]
    | succ k ih =>
      rw [show i-↑(k+1:Nat)+1=i-k by omega]
      exact ⟨e _ (by omega) (by rw [show i-↑(k+1:Nat)+1=i-k by omega,ih.1])
        (by rw [show i-↑(k+1:Nat)+2=i-k+1 by omega,ih.2]),ih.1⟩
  intro j hj
  have r := (s (i-j).toNat).1
  rwa [show i-↑(i-j).toNat=j by omega] at r

theorem back {x : Row} {t : Nat} {n : Int}
    (h : EqualTo (right x 1) (right stock (t+1)) n) :
    EqualTo x (right stock t) (n-130) := by
  obtain ⟨i,lo,hi,a⟩ := sync (t+1) n
  have b : Sync (right x 1) i := by
    rw [Sync,h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
    exact a
  rw [add] at a h
  have p := decode _ _ a
  have q := decode _ _ b
  have e := extend h (by omega : i≤n) (q.1.trans p.1.symm) (q.2.trans p.2.symm)
  exact fun j hj => e _ (by omega)

theorem past {x : Row} {t a : Nat} {n : Int}
    (h : EqualTo (right x t) (right stock (a+t)) n) :
    EqualTo x (right stock a) (n-130*t) := by
  induction t generalizing n with
  | zero =>
    intro i hi
    have v := h i (by omega)
    simpa [right,run] using v
  | succ t ih =>
    rw [add,← Nat.add_assoc] at h
    rw [show n-130*↑(t+1:Nat)=n-130-130*t by omega]
    exact ih (back h)


def radius (xs : Records) := 25686+3696*xs.length

theorem fixed (xs : Records) (x : Bool) :
    (∀ i ≥ 2, row xs x i = false) ∧
    EqualTo (row xs x) stock (-↑(radius xs)) := by
  refine ⟨exterior _ _,?_⟩
  let t := 28*xs.length
  have h : EqualTo (right (row xs x) t) (right stock (0+t)) (-25686-2*t) := by
    intro i hi
    have a := joined xs x i (by unfold t at hi;omega)
    rw [witness] at a
    rw [Nat.zero_add]
    exact a.trans (Spatial.cone (fun _ _ => agrees _ (by omega)))
  have e := past h
  rw [show -↑(radius xs) = -25686-2*(t:Int)-130*t by unfold t radius;omega]
  rw [show right stock 0 = stock by funext j;simp [right,run]] at e
  exact e

theorem one_input (xs : Records) (x y : Bool) : row xs y = Forward.put (row xs x) (-2) y := by
  funext i
  rw [Forward.put]
  rcases header xs y with ⟨a,f,a₁,a₂,a₃⟩
  rcases header xs x with ⟨b,_,b₁,b₂,b₃⟩
  split
  · rename_i h;rw [h,f]
  have d : i ≤ -4 ∨ i = -3 ∨ i = -2+1 ∨ i = -2+2 ∨ i = -2+3 ∨ 2 ≤ i := by omega
  rcases d with h|h|h|h|h|h
  · have e := (suffix xs y 0).trans (suffix xs x 0).symm
    exact read_injective e i (by omega)
  · rw [h,a,b]
  · rw [h,a₁,b₁]
  · rw [h,a₂,b₂]
  · rw [h,a₃,b₃]
  · rw [exterior xs x i h,exterior xs y i h]

end Rule30.Diagonal.Packets.Mini
