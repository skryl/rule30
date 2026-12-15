import Rule30.CompassBellCrestTempoGateSingle
import Rule30.HiddenTileCurtainLimit

/-! An entire infinite stream of literal commands, independent of the
generated test results. Every western cell uses finitely many commands. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stream
open Curtain.Stream (underEq rewindEq)

abbrev Program := Nat → Bool
def drop (p : Program) (n : Nat) : Program := fun i => p (n+i)
def rest (p : Program) := drop p 1

def build (j : Int) (p : Program) : Nat → Row
  | 0 => fun _ => false
  | n+1 => paint j (p 0) (build (j-7) (rest p) n)

variable {x : Row} {j : Int} {s : Bool} {p : Program}

theorem stable (p : Program) (j : Int) (n a b : Nat) (ha : n≤a) (hb : n≤b)
    (i : Int) (l : j-16*↑n≤i) (hi : i<j) : build j p a i=build j p b i := by
  induction n generalizing p j a b i with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [build,build,paint,paint]
        by_cases r : i<j-16
        · rw [if_pos r,if_pos r]
          unfold Restart.under
          apply rewindEq
          intro k hk
          exact ih _ _ _ _ (by omega) (by omega) _ (by omega) (by omega)
        rw [if_neg r,if_neg r]

def material (j : Int) (p : Program) : Row := fun i => build j p (j-i).toNat i

theorem limit (p : Program) (j : Int) (n : Nat) (i : Int) (l : j-16*↑n≤i) (hi : i<j) :
    material j p i=build j p n i := by
  let m := min (j-i).toNat n
  exact stable p j m _ _ (Nat.min_le_left _ _) (Nat.min_le_right _ _) _ (by unfold m;omega) hi

theorem unfoldRow (p : Program) (j : Int) (i : Int) (hi : i<j) :
    material j p i=paint j (p 0) (material (j-7) (rest p)) i := by
  let n := (j-i).toNat
  rw [limit p j (n+1) i (by unfold n;omega) hi,build,paint,paint]
  by_cases r : i<j-16
  · rw [if_pos r,if_pos r]
    unfold Restart.under
    apply rewindEq
    intro k hk
    exact (limit _ _ n _ (by unfold n;omega) (by omega)).symm
  rw [if_neg r,if_neg r]

theorem translateBuild (p : Program) (j r i : Int) (n : Nat) :
    build (j+r) p n (i+r)=build j p n i := by
  induction n generalizing p i j with
  | zero => rfl
  | succ n ih =>
    rw [build,build,paint,paint,show j+r-7=j-7+r by omega]
    simp only [
      show (i+r<j+r-16)=(i<j-16) by apply propext;omega]
    split
    · unfold Restart.under
      rw [show j-7+r-↑(9:Nat)-(i+r)-1=j-7-↑(9:Nat)-i-1 by omega]
      apply rewindEq
      intro k _
      dsimp only
      rw [show j-7+r-↑k-1=j-7-↑k-1+r by omega,ih]
    rw [show i+r-(j+r-16)=i-(j-16) by omega]

theorem translate (p : Program) (j r i : Int) :
    material (j+r) p (i+r)=material j p i := by
  rw [material,material,show j+r-(i+r)=j-i by omega,translateBuild]

def seed (p : Program) (s : Bool) : Row := fun i =>
  if i<0 then material 0 p i else (word s).testBit i.toNat

def Feed (x : Row) (j : Int) (s : Bool) (p : Program) :=
  Strip x j 10 (word s) ∧ ∀i<j,x i=material j p i

theorem ready (s : Bool) (p : Program) : Feed (seed p s) 0 s p := by
  refine ⟨?_,fun _ h => if_pos h⟩
  intro i hi
  rw [seed,if_neg (by omega),show (0+↑i:Int).toNat=i by omega]

theorem Feed.packet (h : Feed x j s p) :
    Prepared x j s (p 0) (material (j-7) (rest p)) :=
  ⟨h.1,fun i l => (h.2 i l).trans (unfoldRow _ _ _ l)⟩

theorem Feed.next (h : Feed x j s p) : Feed (run x 9) (j-7) (nand s (p 0)) (rest p) :=
  h.packet.next

def state (s : Bool) (p : Program) : Nat → Bool
  | 0 => s
  | n+1 => nand (state s p n) (p n)

theorem Feed.forever (h : Feed x j s p) (n : Nat) :
    Feed (run x (9*n)) (j-7*↑n) (state s p n) (drop p n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,state,
      show drop p 0=p by funext i;rw [drop,Nat.zero_add]]
    exact h
  | succ n ih =>
    rw [state,Nat.mul_succ,run_add,show j-7*↑(n+1)=j-7*↑n-7 by omega]
    have e : rest (drop p n)=drop p (n+1) := by
      funext i
      rw [rest,drop,drop,drop,Nat.add_assoc]
    rw [←e]
    exact ih.next

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stream
