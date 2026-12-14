import Rule30.TwinControl

/-!
Two independent strings enter in literal cells. The accumulator at
the end of each packet tests equality of all pairs through that packet.
The result also acts on the original A ray of the next packet.
-/
namespace Rule30.Twin
open RingScan

def compare (a b : Tape) : Program := fun k => ⟨a k,b k,true⟩
def same (a b : Tape) : Tape := fun k => !(a k ^^ b k)

variable (a b : Tape) {n k : Nat}

theorem check_step (v : Bool) (k : Nat) :
    advance (compare a b k) v=(v && same a b k) := by
  simp only [advance,compare,same,Op.diff]
  cases a k <;> cases b k <;> cases v <;> rfl

theorem agrees (k : Nat) : fold (compare a b) true k=true ↔ ∀ j<k,a j=b j := by
  induction k with
  | zero => exact ⟨fun _ _ h => by omega,fun _ => rfl⟩
  | succ k ih =>
    have s : same a b k=true ↔ a k=b k := by
      unfold same
      cases a k <;> cases b k <;> decide
    rw [fold,check_step,Bool.and_eq_true,ih,s]
    constructor
    · intro f j h
      by_cases e : j=k
      · subst j;exact f.2
      exact f.1 _ (by omega)
    exact fun h => ⟨fun _ f => h _ (by omega),h k (by omega)⟩

theorem equality (h : k<n) :
    atTime (seed (compare a b) n true) (date₃ n) (index k+41)=true ↔
    ∀ j≤k,a j=b j := by
  rw [value _ _ h,agrees]
  exact ⟨fun f _ e => f _ (by omega),fun f _ e => f _ (by omega)⟩

theorem stored (h : k<n) :
    let x := seed (compare a b) n true
    x (index k)=a k ∧ x (index k+7)=b k ∧
    atTime x (date₁ n) (index k+7)=(a k ^^ b k) ∧
    atTime x (date₁ n) (index k+20)=(a k ^^ b k) ∧
    atTime x (date₂ n) (index k+7)=same a b k ∧
    atTime x (date₂ n) (index k+26)=same a b k := by
  have r := ordinary (compare a b) true h
  refine ⟨raw_cell _ _ h (show 0<42 by decide),raw_cell _ _ h (by decide),
    r.xorB,r.operand,r.equalB,?_⟩
  rw [r.branch]
  simp [normal,compare,same,Op.diff]

theorem consumed (h : k+1<n) :
    let x := seed (compare a b) n true
    atTime x (date₃ n) (index (k+1))=
      (!a (k+1) ^^ atTime x (date₃ n) (index k+41)) := by
  dsimp only
  rw [(ordinary _ _ h).thirdA,value _ _ (by omega)]
  rfl

theorem arbitrary (d : Tape) (k : Nat) :
    selected (compare a b) d true k=true ↔ ∀ i<k,d i=true := by
  induction k with
  | zero => exact ⟨fun _ _ h => by omega,fun _ => rfl⟩
  | succ k ih =>
    rw [selected,show (compare a b k).neg=true by rfl]
    simp only [Bool.not_true,Bool.xor_false,Bool.and_eq_true,ih]
    constructor
    · intro f i h
      by_cases e : i=k
      · subst i;exact f.2
      exact f.1 _ (by omega)
    exact fun h => ⟨fun _ f => h _ (by omega),h k (by omega)⟩

end Rule30.Twin
