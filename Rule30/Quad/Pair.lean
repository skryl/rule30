import Rule30.Quad.Test

/-!
State-preserving programs with equal and opposite corrections in two
selected lanes. The two cyclic permutations move the pair to any
ordered pair of distinct lanes at a fixed cost. This permits preparing
products using signs separately, without evaluating the product when
writing the input.
-/
namespace Rule30.Quad.Poly

structure Cost where
  nominal : Nat
  size : Nat

def add (a b : Cost) : Cost := ⟨a.nominal + b.nominal,a.size+b.size⟩
def times (n : Nat) (a : Cost) : Cost := ⟨n*a.nominal,n*a.size⟩

structure Block (u : List Op) (a : Cost) (f : Q → Int) : Prop where
  endState : ∀ s, finish s u = s
  nominal : ∀ s, (beats s u:Int) = ↑a.nominal + f s
  size : cells u = a.size

def gain (i j : Q) (x : Int) (s : Q) :=
  (if s=i then x else 0) - (if s=j then x else 0)

abbrev Pair (u : List Op) (a : Cost) (x : Int) := Block u a (gain 0 1 x)

variable {u v : List Op} {a b : Cost} {f g : Q → Int} {x y : Int}

theorem Block.concat (h : Block u a f) (k : Block v b g) :
    Block (u++v) (add a b) (fun s => f s+g s) := by
  constructor
  · intro s
    rw [(append _ _ _).1,h.endState,k.endState]
  · intro s
    rw [(append _ _ _).2.1,h.endState,Int.natCast_add,h.nominal,k.nominal,add]
    dsimp only
    omega
  rw [(append _ _ 0).2.2,h.size,k.size]
  rfl

def index (i j : Q) := (j-i).val - 1

def front (i j : Q) : List Op := List.replicate i.val .roll ++ List.replicate (index i j) .turn
def back (i j : Q) : List Op :=
  List.replicate (3-index i j) .turn ++ List.replicate (4-i.val) .roll

def exchange (i j : Q) (u : List Op) := (front i j ++ u) ++ back i j

def charge (a : Cost) : Cost := ⟨a.nominal+165,a.size+2948⟩

private theorem move_ok : ∀ i j s : Q, i ≠ j →
    let z := finish s (front i j)
    (z=0 ↔ s=i) ∧ (z=1 ↔ s=j) ∧
    finish z (back i j) = s ∧
    beats s (front i j) + beats z (back i j) = 165 ∧
    cells (front i j) + cells (back i j) = 2948 := by decide +kernel

theorem move (h : Pair u a x) (i j : Q) (ne : i≠j) :
    Block (exchange i j u) (charge a) (gain i j x) := by
  have aux (s : Q) :
      finish s (exchange i j u) = s ∧
      (beats s (exchange i j u):Int) = ↑(charge a).nominal + gain i j x s ∧
      cells (exchange i j u) = (charge a).size := by
    obtain ⟨l,r,k,t,d⟩ := move_ok i j s ne
    obtain ⟨e,b,c⟩ := append (front i j) u s
    obtain ⟨e',b',c'⟩ := append (front i j ++ u) (back i j) s
    rw [h.endState] at e
    rw [e,k] at e'
    rw [e,b] at b'
    rw [c,h.size] at c'
    have z := h.nominal (finish s (front i j))
    simp only [gain,l,r] at z
    rw [exchange,e',b',c',charge,gain]
    dsimp only
    exact ⟨rfl,by omega,by omega⟩
  exact ⟨fun s => (aux s).1,fun s => (aux s).2.1,(aux 0).2.2⟩

def unit := tally [(0,true),(1,false)]
def unitCost : Cost := ⟨298,5408⟩

theorem unit_ok : Pair unit unitCost 1 := by
  constructor
  · exact fun s => (accumulated s _).1
  · intro s
    rw [unit,(accumulated _ _).2.1]
    decide +revert +kernel
  exact (accumulated 0 _).2.2

theorem empty : Pair [] ⟨0,0⟩ 0 := by
  exact ⟨fun _ => rfl,by decide +kernel,rfl⟩

theorem plus (h : Pair u a x) (k : Pair v b y) : Pair (u++v) (add a b) (x+y) := by
  have eq : gain 0 1 (x+y) = fun s => gain 0 1 x s + gain 0 1 y s := by
    funext s
    unfold gain
    split <;> split <;> omega
  rw [Pair,eq]
  exact h.concat k

theorem negative (h : Pair u a x) : Pair (exchange 1 0 u) (charge a) (-x) := by
  have eq : gain 0 1 (-x) = gain 1 0 x := by
    funext s
    unfold gain
    split <;> split <;> omega
  rw [Pair,eq]
  exact move h 1 0 (by decide)

end Rule30.Quad.Poly
