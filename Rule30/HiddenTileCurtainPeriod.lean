import Rule30.HiddenTileCurtainFar
import Rule30.PacketSpatial

/-!
A repeated query suffix induces a repeated physical western tail.
The proof works even if an earlier query reports. A bounded search
for matching windows computes the spatial offset and period.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Diagonal.Packets
open Plan.Packed (pack pack_lt pack_bit)

def level (t : Nat) : Int := -3*↑t-1

theorem determined {s : Program} {n k : Nat} (lt : k<n) (same : atQuery s n=atQuery s k) :
    Spatial.Determined (material s) (level (elapsed s n)) (2*elapsed s n) := by
  have z := strict s lt
  apply Spatial.determines (s:=elapsed s k) (d:=elapsed s n-elapsed s k)
    (by omega) (by omega)
  intro i hi
  unfold Ground.right
  unfold level at hi
  rw [show i+↑(elapsed s n-elapsed s k)+↑(elapsed s k)=i+↑(elapsed s n) by omega,
    distant s n _ (by omega),distant s k _ (by omega),same]

def index (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else index f n

theorem finds {f : Nat → Bool} {n : Nat} (e : ∃ i≤n, f i=true) : f (index f n)=true := by
  induction n with
  | zero =>
    obtain ⟨i,l,h⟩ := e
    rwa [index,←show i=0 by omega]
  | succ n ih =>
    rw [index]
    split
    · assumption
    rename_i bad
    obtain ⟨i,l,h⟩ := e
    have : i≠n+1 := fun e => bad (e ▸ h)
    exact ih ⟨i,by omega,h⟩

def choosePair (m : Nat) (f : Nat → Nat) :=
  let ok := fun i j => decide (i<j ∧ j≤m ∧ f i=f j)
  let i := index (fun i => (List.range (m+1)).any (ok i)) m
  (i,index (ok i) m)

theorem chosen (m : Nat) (f : Nat → Nat) (h : ∀ i, f i<m) :
    let p := choosePair m f
    p.1<p.2 ∧ p.2≤m ∧ f p.1=f p.2 := by
  let ok := fun i j => decide (i<j ∧ j≤m ∧ f i=f j)
  let good := fun i => (List.range (m+1)).any (ok i)
  have u : ∃ i≤m, good i=true := by
    obtain ⟨i,j,l,r,z⟩ := Cascade.duplicate m f h
    exact ⟨i,by omega,List.any_eq_true.mpr
      ⟨j,List.mem_range.mpr (by omega),decide_eq_true ⟨l,r,z⟩⟩⟩
  obtain ⟨j,r,z⟩ := List.any_eq_true.mp (finds u)
  have g : ∃ j≤m, ok (index good m) j=true :=
    ⟨j,by have := List.mem_range.mp r;omega,z⟩
  exact of_decide_eq_true (finds g)

def window (x : Row) (a : Int) (w i : Nat) := pack (fun j => x (a-↑i+↑(j+1))) w
def offsets (x : Row) (a : Int) (w : Nat) := choosePair (2^w) (window x a w)

theorem bounded (x : Row) (a : Int) (w : Nat) :
    let e := offsets x a w
    e.1<e.2 ∧ e.2≤2^w ∧ window x a w e.1=window x a w e.2 :=
  chosen _ _ (fun _ => pack_lt _ _)

theorem repeats {x : Row} {a : Int} {w : Nat} (d : Spatial.Determined x a w) :
    let e := offsets x a w
    ∀ i, i≤a-↑e.1 → x (i-↑(e.2-e.1))=x i := by
  let e := offsets x a w
  dsimp only
  obtain ⟨l,_,z⟩ := bounded x a w
  change e.1<e.2 at l
  have cells (u : Nat) (p : 0<u) (q : u≤w) : x (a-↑e.2+↑u)=x (a-↑e.1+↑u) := by
    have f := congrArg (fun t : Nat => t.testBit (u-1)) z
    dsimp only [window] at f
    rw [pack_bit,pack_bit,decide_eq_true (show u-1<w by omega),Bool.true_and,
      Bool.true_and,show u-1+1=u by omega] at f
    exact f.symm
  have move (n : Nat) : ∀ u : Nat, 0<u → u≤w →
      x (a-↑e.2-↑n+↑u)=x (a-↑e.1-↑n+↑u) := by
    induction n with
    | zero => simpa using cells
    | succ n ih =>
      intro u p q
      by_cases h : u=1
      · rw [show a-↑e.2-↑(n+1)+↑u=a-↑e.2-↑n by omega,
          show a-↑e.1-↑(n+1)+↑u=a-↑e.1-↑n by omega]
        exact d _ (by omega) _ (by omega) ih
      rw [show a-↑e.2-↑(n+1)+↑u=a-↑e.2-↑n+↑(u-1) by omega,
        show a-↑e.1-↑(n+1)+↑u=a-↑e.1-↑n+↑(u-1) by omega]
      exact ih _ (by omega) (by omega)
  intro i hi
  change i≤a-↑e.1 at hi
  let n := (a-↑e.1-i).toNat
  have f := d _ (by omega) _ (by omega) (move n)
  rw [show a-↑e.2-↑n=i-↑(e.2-e.1) by unfold n;omega,
    show a-↑e.1-↑n=i by unfold n;omega] at f
  exact f

end Rule30.HiddenTile.Curtain.Stream
