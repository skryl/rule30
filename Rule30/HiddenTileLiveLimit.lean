import Rule30.HiddenTileLiveWrite

/-! The lower program is fixed independently of the live
input. Each transition recovers the next complete half-row. -/
namespace Rule30.HiddenTile.Live
open Turn (Command)
open Curtain.Stream (underEq)
open Loop (shift translate)

abbrev Program := Nat → Command
def next (s : Program) : Program := fun i => s (i+1)
def atStep (s : Program) (n : Nat) : Program := fun i => s (n+i)
def load (s : Program) (y : Row) := paint 0 (s 0) (shift (-63) y)

variable {x y : Row}

theorem loadEq (s : Program) (i : Int) (h : ∀ l, i+151≤l → x l=y l) :
    load s x i=load s y i := by
  unfold load paint
  split
  · rename_i e
    apply underEq _ _ _ _ (by omega)
    intro j hj
    unfold Turn.paint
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
    (i : Int) (l : -151*↑n≤i) : build s a i=build s b i := by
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

def material (s : Program) : Row := fun i => build s ((-i).toNat/151+2) i

theorem limit (s : Program) (n : Nat) (i : Int) (l : -151*↑n≤i) :
    material s i=build s (n+1) i := by
  by_cases h : i<0
  · exact stable s (((-i).toNat+150)/151) _ _ (by omega) (by omega) i (by omega)
  exact stable s 0 _ _ (by omega) (by omega) i (by omega)

theorem unfoldRow (s : Program) : material s=load s (material (next s)) := by
  funext i
  let n := (-i).toNat
  rw [limit s (n+1) i (by unfold n;omega),build]
  apply loadEq
  intro j h
  exact (limit (next s) n j (by unfold n;omega)).symm

theorem translated (x : Row) (j : Int) (a : Command) :
    Turn.paint (j-4) a (shift (j-63) x)=shift j (Turn.paint (-4) a (shift (-63) x)) := by
  funext i
  rw [show shift (j-63) x=shift j (shift (-63) x) from by
    funext k;unfold shift;rw [show k-(j-63)=k-j- -63 by omega]]
  change Turn.paint _ _ _ i=Turn.paint _ _ _ (i-j)
  rw [Turn.paint,Turn.paint]
  by_cases h : i<j-4-137
  · rw [if_pos h,if_pos (by omega),show j-4-59=j+(-4-59) by omega,translate]
  rw [if_neg h,if_neg (by omega),show i-(j-4-137)=i-j-(-4-137) by omega]

theorem layout (s : Program) (j : Int) (i : Int) :
    material s (i-j)=paint j (s 0) (shift (j-63) (material (next s))) i := by
  rw [unfoldRow s,load,paint,paint,translated]
  by_cases l : i<j-151
  · rw [if_pos (by omega),if_pos l,show j-141=j+(0-141) by omega,translate,show (0:Int)-4= -4 by omega]
  rw [if_neg (by omega),if_neg l,show i-j-(0-151)=i-(j-151) by omega]

end Rule30.HiddenTile.Live
