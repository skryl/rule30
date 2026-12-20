import Rule30.TransitSingleCopy
import Rule30.SelectorAtlas

/-!
Conditional strong completeness on the line. The consecutive variables
appear from west to east in their ordinary order. Bits 0, 1, k+2 are
a low target and two high delimiters. The finite exterior beyond the
eastern delimiter is independent of all valuations and truth tables.
-/
namespace Rule30.Transit.SingleCopy
open Arithmetic
open Selector (Address Table)
open HiddenTile.Fir (view view_run)
variable {k : Nat}

def tape (z : Address k) (i : Nat) : Bool :=
  if h : 1≤i ∧ i≤k then z ⟨k-i,by omega⟩ else decide (i≤k+1)

def read (a : Address (k+1)) : Address k := fun j => a ⟨k-j.val,by omega⟩

theorem decoded (z : Address k) : read (inputs (k+1) (tape z))=z := by
  funext j
  unfold read inputs tape
  simp only [dif_pos (show 1 ≤ k-j.val ∧ k-j.val ≤ k by omega)]
  exact congrArg z (Fin.ext (by dsimp;omega))

def line (x : X) (z : Address k) : Row :=
  view (seed (k+3) x (tape z)) (-↑(k+2:Nat))

theorem layout (x : X) (z : Address k) (i : Int) :
    line x z i =
      if h : 2≤i ∧ i≤(k:Int)+1 then z ⟨(i-2).toNat,by omega⟩
      else if (k:Int)+2<i then x.val (i-↑k-3).toNat
      else decide (i=1 ∨ i=↑k+2) := by
  rw [line,view,seed]
  by_cases e : (k:Int)+2<i
  · rw [if_pos (by omega),dif_neg (by omega),if_pos e]
    exact congrArg x.val (by omega)
  rw [if_neg (by omega),if_neg e]
  by_cases d : 2≤i ∧ i≤(k:Int)+1
  · rw [dif_pos d,if_pos (by omega),tape,dif_pos (by omega)]
    exact congrArg z (Fin.ext (by dsimp;omega))
  rw [dif_neg d]
  split
  · rw [tape,dif_neg (by omega)]
    exact decide_eq_decide.mpr (by omega)
  · symm;exact decide_eq_false (by omega)

theorem finiteLine (x : X) :
    ∃ n : Nat, ∀(z : Address k) i, i<0 ∨ (n:Int)≤i → line x z i=false := by
  obtain ⟨n,f⟩ := x.property
  refine ⟨k+3+n,fun z i e => ?_⟩
  rw [layout,dif_neg (by omega)]
  split
  · exact f _ (by omega)
  · exact decide_eq_false (by omega)

def Shows (x : X) (f : Table k) (t : Nat) :=
  ∀z : Address k, ∀i : Nat, i<k+3 →
    run (line x z) t (↑t+(i:Int)) = if i=0 then f z else line x z i

theorem showAll (g : Gates) (k : Nat) : ∃ x : X, ∀f : Table k, ∃ t, Shows x f t := by
  obtain ⟨x,h⟩ := g (k+1)
  refine ⟨x, fun f => ?_⟩
  obtain ⟨t,e⟩ := h (f ∘ read)
  refine ⟨t,fun z i hi => ?_⟩
  rw [line,view_run,view,show -↑(k+2:Nat)+(↑t+(i:Int))=↑t-↑(k+2-i:Nat) by omega,
    e _ _ (by omega),result,Function.comp_apply,decoded]
  by_cases l : i=0
  · subst i;rw [if_pos (by omega),if_pos rfl]
    have off : tape z (k+2-0)=false := by rw [tape,dif_neg (by omega)];exact decide_eq_false (by omega)
    rw [off,Bool.false_xor]
  rw [if_neg (by omega),if_neg l,view,seed,if_neg (by omega),
    if_pos (by omega),show (-(-↑(k+2:Nat)+(i:Int))).toNat=k+2-i by omega]

theorem bounded (g : Gates) (k : Nat) :
    ∃ (x : X) (H : Nat), ∀f : Table k, ∃t≤H, Shows x f t := by
  obtain ⟨x,h⟩ := showAll g k
  have bound (l : List (Table k)) : ∃H,∀f∈l, ∃t≤H, Shows x f t := by
    induction l with
    | nil => exact ⟨0,fun _ e => by simp at e⟩
    | cons f fs ih =>
      obtain ⟨t,e⟩ := h f
      obtain ⟨H,q⟩ := ih
      refine ⟨H+t, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl|tail
      · exact ⟨t,by omega,e⟩
      obtain ⟨u,a,c⟩ := q b tail
      exact ⟨u,by omega,c⟩
  obtain ⟨H,b⟩ := bound (Selector.tables k)
  exact ⟨x,H,fun f => b f (Selector.includes f)⟩

end Rule30.Transit.SingleCopy
