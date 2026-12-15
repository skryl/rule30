import Rule30.Stream
import Rule30.Locality

/-!
Cellwise, causal synthesis of an infinite time column. The first n
values determine exactly the n western input bits ending at the
origin, with an arbitrary fixed right side. The finite implementation
is the usual Stream compiler. No eventually constant assumption is
needed for the infinite version.
-/
namespace Rule30.Two.Column

theorem edge {x y : Row} {i : Int} (h : ∀ j>i, x j=y j) (t : Nat) :
    run x t (i+t)=run y t (i+t) ↔ x i=y i := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have eq (j : Int) (l : i+t<j) : run x t j=run y t j :=
      light_cone (fun k lo _ => h k (by omega))
    rw [run,run,Rule30.step,Rule30.step,show i+↑(t+1:Nat)-1=i+t by omega,
      eq (i+↑(t+1:Nat)) (by omega),eq (i+↑(t+1:Nat)+1) (by omega),localRule,localRule,← ih]
    exact Bool.xor_left_inj

theorem west {x y : Row} {n : Nat} (r : ∀ j>0, x j=y j)
    (g : ∀ t<n, run x t 0=run y t 0) (i : Int) (hi : -(n:Int)<i) : x i=y i := by
  induction n generalizing i with
  | zero => exact r _ (by omega)
  | succ n ih =>
    by_cases l : -(n:Int)<i
    · exact ih (fun _ h => g _ (by omega)) i l
    rw [show i= -(n:Int) by omega]
    apply (edge (fun j h => ih (fun _ a => g _ (by omega)) j h) n).mp
    rw [show -(n:Int)+n=0 by omega]
    exact g n (by omega)

def bits (f : Nat → Bool) (n : Nat) := (List.range n).map f
def seed (f : Nat → Bool) (x : Row) (n : Nat) := Stream.prescribe (bits f n) x
def row (f : Nat → Bool) (x : Row) : Row := fun i => seed f x ((-i).toNat+1) i

variable (f : Nat → Bool) (x : Row)

theorem east (i : Int) (l : 0<i) : row f x i=x i := Stream.prescribe_right _ _ _ l

theorem value {t n : Nat} (h : t<n) : run (seed f x n) t 0=f t := by
  rw [seed,Stream.prescribe_trace,bits,List.getElem?_map,List.getElem?_eq_getElem
    (by rw [List.length_range];omega),List.getElem_range]
  rfl

theorem segment (n : Nat) (i : Int) (l : -(n:Int)<i) : row f x i=seed f x n i := by
  let k := (-i).toNat+1
  apply west (n:=min k n) (x:=seed f x k) (y:=seed f x n) _ _ i (by unfold k;omega)
  · intro j hj
    rw [seed,seed,Stream.prescribe_right _ _ j hj,Stream.prescribe_right _ _ j hj]
  intro t ht
  rw [value _ _ (by omega),value _ _ (by omega)]

theorem trace (t : Nat) : run (row f x) t 0=f t := by
  have h : run (row f x) t 0=run (seed f x (t+1)) t 0 :=
    light_cone (fun i l _ => segment f x _ _ (by omega))
  exact h.trans (value _ _ (by omega))

theorem eventually_high {n : Nat} (u : ∀ t, n≤t → f t=true) :
    row f x=seed f x n := by
  funext i
  apply west (n:=(-i).toNat+1) _ _ i (by omega)
  · intro j hj
    rw [east _ _ _ hj,seed,Stream.prescribe_right _ _ _ hj]
  intro t _
  rw [trace]
  by_cases h : t<n
  · exact (value _ _ h).symm
  rw [u _ (by omega),seed,Stream.prescribe_trace,bits,List.getElem?_eq_none
    (by rw [List.length_map,List.length_range];omega)]
  rfl

end Rule30.Two.Column
