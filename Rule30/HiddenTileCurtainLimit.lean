import Rule30.HiddenTileCurtainPacket

/-!
An infinite stream of queries determines a possibly infinite
western input. Each individual site needs a finite prefix. The
clock inverses are contractive in the following elementary sense:
one more installed stage extends a common suffix by at least
one site to the west.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Restart (ladder rewind under gap edge)

variable {x y : Row} {k t u : Nat} {f g : Nat → Bool}

theorem ladderEq (q : Nat) (h : ∀ i, i<k → f i=g i) :
    ladder q f k=ladder q g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ladder,ladder,ih (fun i l => h i (by omega)),h k (by omega)]

theorem rewindEq (c : Nat → Nat) (h : ∀ i, i≤k → f i=g i) :
    rewind c t u f k=rewind c t u g k := by
  induction u generalizing k t with
  | zero => exact h _ (Nat.le_refl _)
  | succ u ih =>
    rw [rewind,rewind]
    dsimp only
    rw [ladderEq _ (fun i l => ih (fun j r => h j (by omega)))]

theorem underEq (c : Nat → Nat) (j : Int) (d : Nat) (i : Int)
    (low : i<j-↑d) (h : ∀ l, i+↑d≤l → x l=y l) : under c j d x i=under c j d y i := by
  unfold under
  apply rewindEq
  intro r hr
  exact h _ (by omega)

abbrev Program := Nat → Query

def next (s : Program) : Program := fun i => s (i+1)
def extent (s : Program) := size (s 0).word.length
def load (s : Program) (y : Row) :=
  plant (s 0).threshold (s 0).word (extent (next s)) y

theorem loadEq (s : Program) (i : Int) (h : ∀ l, i+1≤l → x l=y l) :
    load s x i=load s y i := by
  unfold load plant
  split
  · rename_i low
    apply underEq _ _ _ _ (by unfold port at low;omega)
    intro r hr
    unfold model
    split
    · rename_i z
      exact underEq _ _ _ _ z (fun l p => h l (by unfold gap at *;omega))
    rfl
  rfl

def build (s : Program) : Nat → Row
  | 0 => Restart.stripe
  | n+1 => load s (build (next s) n)

theorem stable (s : Program) (n a b : Nat) (ha : n<a) (hb : n<b)
    (i : Int) (l : -↑n≤i) : build s a i=build s b i := by
  induction n generalizing s a b i with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [build,build,load,load,plant,plant,if_neg (by unfold port;omega),
          if_neg (by unfold port;omega)]
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [build,build]
        apply loadEq
        intro j hi
        exact ih _ _ _ (by omega) (by omega) j (by omega)

def material (s : Program) : Row := fun i => build s ((-i).toNat+1) i

theorem limit (s : Program) (n : Nat) (i : Int) (l : -↑n≤i) :
    material s i=build s (n+1) i :=
  stable s (-i).toNat _ _ (by omega) (by omega) i (by omega)

theorem unfoldRow (s : Program) : material s=load s (material (next s)) := by
  funext i
  let n := (-i).toNat
  rw [limit s (n+1) i (by unfold n;omega),build]
  apply loadEq
  intro j h
  exact (limit (next s) n j (by unfold n;omega)).symm

end Rule30.HiddenTile.Curtain.Stream
