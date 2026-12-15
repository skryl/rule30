import Rule30.HiddenTileBufferPacket

/-! A stream of commands fixes a western half-row. Each added
command extends the known part by 971 sites, so every bit can be
computed from a finite prefix. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Command paint idlePair window tone)
open Curtain.Stream (underEq)
open Restart (under)

abbrev Program := Nat → Command
def next (s : Program) : Program := fun i => s (i+1)
def atStep (s : Program) (n : Nat) : Program := fun i => s (n+i)
def shift (j : Int) (y : Row) : Row := fun i => y (i-j)
def load (s : Program) (y : Row) := paint 0 (s 0) (shift (-141) y)

variable {x y : Row}

theorem loadEq (s : Program) (i : Int) (h : ∀ l, i+971≤l → x l=y l) :
    load s x i=load s y i := by
  unfold load paint
  split
  · rename_i e
    apply underEq _ _ _ _ (by omega)
    intro j hj
    unfold Buffer.window
    split
    · rename_i l
      apply underEq _ _ _ _ (by omega)
      intro k hk
      unfold shift;exact h _ (by omega)
    rfl
  rfl

def build (s : Program) : Nat → Row
  | 0 => Restart.stripe
  | n+1 => load s (build (next s) n)

theorem stable (s : Program) (n a b : Nat) (ha : n<a) (hb : n<b)
    (i : Int) (l : -971*↑n≤i) : build s a i=build s b i := by
  induction n generalizing s a b i with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [build,build,load,load,paint,paint,if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [build,build]
        apply loadEq
        intro j hj
        exact ih _ _ _ (by omega) (by omega) j (by omega)

def material (s : Program) : Row := fun i => build s ((-i).toNat/971+2) i

theorem limit (s : Program) (n : Nat) (i : Int) (l : -971*↑n≤i) :
    material s i=build s (n+1) i := by
  by_cases h : i<0
  · exact stable s (((-i).toNat+970)/971) _ _ (by omega) (by omega) i (by omega)
  exact stable s 0 _ _ (by omega) (by omega) i (by omega)

theorem unfoldRow (s : Program) : material s=load s (material (next s)) := by
  funext i
  let n := (-i).toNat
  rw [limit s (n+1) i (by unfold n;omega),build]
  apply loadEq
  intro j h
  exact (limit (next s) n j (by unfold n;omega)).symm

end Rule30.HiddenTile.Loop
