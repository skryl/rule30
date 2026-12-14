import Rule30.Sections

/-!
Local recovery in a synchronous diagonal scan. A block has a fixed
length. Each incoming state specifies an equally long list of passes.
The input symbol determines an output symbol and the state for the next
block, with the same action on any further continuation.

The inverse of one pass uses just two adjacent output digits. Hence an
old symbol sufficiently far from the boundary is determined by a bounded
window of new symbols, independently of the initial control.
-/
namespace Rule30.Diagonal.Sections

theorem undo_window {u v : Tape} {i : Nat} (a b : List Key)
    (len : a.length=b.length) (far : a.length≤i)
    (same : ∀ j, i≤j+a.length → j≤i → u j=v j) :
    reverseKeys a u i=reverseKeys b v i := by
  induction a generalizing b u v with
  | nil =>
    cases b with
    | nil => exact same i (by simp) (by omega)
    | cons => simp at len
  | cons k ks ih =>
    cases b with
    | nil => simp at len
    | cons l ls =>
      simp only [List.length_cons,Nat.succ.injEq] at len far same
      rw [reverseKeys,reverseKeys]
      refine ih ls len (by omega) ?_
      intro j h jle
      cases j with
      | zero => omega
      | succ j =>
        rw [dec,dec,same (j+1) (by omega) jle,same j (by omega) (by omega)]

theorem restore {u v : Tape} {i m : Nat} {a b : List Key}
    (len : a.length=b.length) (far : a.length≤i) (hi : i<m)
    (same : Same m (applyKeys a u) (applyKeys b v)) : u i=v i := by
  have e := undo_window a b len far (fun j _ hj => same j (by omega))
  rwa [(invert _ _).1,(invert _ _).1] at e

/-- Work backwards from the desired new symbol. This form covers any
symbol permutation chosen by the state. -/
structure Blocks (Q D : Type) where
  width : Nat
  passes : Nat
  code : D → Tape
  keys : Q → List Key
  prior : Q → D → D
  emit : Q → D → Q
  positive : 0 < width
  separate : ∀ d e, Same width (code d) (code e) → d=e
  length : ∀ q, (keys q).length=passes

namespace Blocks
variable {Q D : Type} (g : Blocks Q D)

def put (d : D) (u : Tape) : Tape :=
  fun i => if i<g.width then g.code d i else u (i-g.width)

def Works : Prop :=
  ∀ q d u, applyKeys (g.keys q) (g.put (g.prior q d) u) =
    g.put d (applyKeys (g.keys (g.emit q d)) u)

def advance (g : Blocks Q D) (q : Q) : List D → Q
  | [] => q
  | d::w => g.advance (g.emit q d) w

def input (g : Blocks Q D) (q : Q) : List D → Tape
  | [] => fun _ => zero
  | d::w => g.put (g.prior q d) (g.input (g.emit q d) w)

def pack (g : Blocks Q D) : List D → Tape
  | [] => fun _ => zero
  | d::w => g.put d (g.pack w)

/-- Only the encoded finite words need to work. No condition is placed
on the output past the final symbol. -/
def Realizes : Prop :=
  ∀ q w, Same (g.width*w.length) (applyKeys (g.keys q) (g.input q w)) (g.pack w)

theorem Works.realizes {g : Blocks Q D} (ok : g.Works) : g.Realizes := by
  intro q w
  induction w generalizing q with
  | nil => simp [Same]
  | cons d w ih =>
    rw [input,ok,pack,List.length_cons,Nat.mul_succ]
    intro i hi
    simp only [put]
    split
    · rfl
    exact ih _ (i-g.width) (by omega)

theorem injective (ok : g.Realizes) (q : Q) (d e : D)
    (eq : g.prior q d=g.prior q e) : d=e := by
  apply g.separate
  intro i hi
  have f := ok q [d] i (by simpa)
  have h := ok q [e] i (by simpa)
  simp only [input,pack,put,eq,hi,if_true] at f h
  exact f.symm.trans h

theorem output (ok : g.Realizes) (q r : Q) (w : List D) :
    Same (g.width*w.length) (applyKeys (g.keys q) (g.input q w))
      (applyKeys (g.keys r) (g.input r w)) :=
  fun i hi => (ok q w i hi).trans (ok r w i hi).symm

theorem last (q : Q) (w : List D) (d : D) (i : Nat) (hi : i<g.width) :
    g.input q (w++[d]) (g.width*w.length+i) = g.code (g.prior (g.advance q w) d) i := by
  induction w generalizing q with
  | nil => simp [advance,input,put,hi]
  | cons a w ih =>
    rw [List.cons_append,input,advance,List.length_cons,Nat.mul_succ,put,if_neg (by omega),
      show g.width*w.length+g.width+i-g.width=g.width*w.length+i by omega]
    exact ih _

/-- Given a sufficiently long output prefix, even a completely unknown
initial command cannot change the next recovered input symbol. -/
theorem forget (ok : g.Realizes) (q r : Q) (w : List D) (d : D)
    (far : g.passes≤g.width*w.length) :
    g.prior (g.advance q w) d = g.prior (g.advance r w) d := by
  apply g.separate
  intro i hi
  rw [←g.last q w d i hi,←g.last r w d i hi]
  refine restore (m:=g.width*(w++[d]).length) (a:=g.keys q) (b:=g.keys r)
    (by rw [g.length,g.length]) (by rw [g.length];omega) ?_ (g.output ok _ _ _)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.mul_succ]
  omega

end Blocks
end Rule30.Diagonal.Sections
