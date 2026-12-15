import Rule30.CompassBellCrestTempoFieldVeto

/-! Fresh physical destinations. Along each selected right-moving
ray all inputs have identical histories through six ticks of this
round. The pulse arrives on the seventh and writes on the eighth. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Turn (Present path pathStep)
open Restart (Bits)

variable {x y : Row} {j : Int}

theorem checkedPreload : ∀k : Fin 7,
    2≤(path (9,packet) k.val).1 ∧
    (path (9,packet) k.val).2.testBit 1=decide (k.val%2=0) := by decide +kernel

theorem West.preload (p : West x j) (t : Nat) (h : t<7) :
    run x t (j-8+↑t)=decide (t%2=0) := by
  have z : Present x (j-9) 0 (9,packet) := by rw [Present,Ruler.origin];exact p.last
  have g := pathStep z t
  rw [Present] at g
  obtain ⟨a,b⟩ := checkedPreload ⟨t,h⟩
  have e := (g 1 a).trans b
  rwa [Ruler.frame,show j-9+↑(1:Nat)+↑t=j-8+↑t by omega] at e

theorem West.unique (p : West x j) (q : West y j) (i : Int) (l : i<j) : x i=y i := by
  let k := (j-i).toNat
  have e (k : Nat) (i : Int) (lo : j-↑k≤i) (hi : i<j) : x i=y i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      by_cases h : j-115≤i
      · have f := (p.1 (i-j+115).toNat (by omega)).trans (q.1 (i-j+115).toNat (by omega)).symm
        rwa [show j-115+↑(i-j+115).toNat=i by omega] at f
      have f := (p.2 (i+67) (by omega)).trans
        ((ih (i+67) (by omega) (by omega)).trans (q.2 (i+67) (by omega)).symm)
      rwa [Int.add_sub_cancel] at f
  exact e k i (by unfold k;omega) l

def ray (n : Nat) : Int := -9*↑n-17

theorem distinct {n m : Nat} (h : n<m) : ray m+9≤ray n := by unfold ray;omega

theorem preload (w : Bits) (n t : Nat) (l : t<7) :
    run (code.row w) (8*(n+1)+t) (ray n+↑(8*(n+1)+t))=decide (t%2=0) := by
  rw [run_add,show ray n+↑(8*(n+1)+t)=site n-8+↑t by unfold ray site;omega]
  exact (prepared w n).1.1.preload t l

theorem fresh (w v : Bits) (n t : Nat) (l : t<8*(n+1)+7) :
    run (code.row w) t (ray n+↑t)=run (code.row v) t (ray n+↑t) := by
  by_cases h : 8*(n+1)≤t
  · rw [show t=8*(n+1)+(t-8*(n+1)) by omega,preload _ _ _ (by omega),
      preload _ _ _ (by omega)]
  have f := (start w).repeat (t/8)
  have g := (start v).repeat (t/8)
  rw [←Nat.div_add_mod t 8,run_add,run_add]
  apply light_cone
  intro i lo hi
  exact f.unique g _ (by unfold ray at hi;omega)

theorem forever (x : Row) (j : Int) (t : Nat) :
    let y := Five.Stock.flip x j
    run y t (j+↑t)=(!run x t (j+↑t)) ∧ ∀i>j+↑t,run y t i=run x t i := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero,Int.add_zero]
    exact ⟨if_pos rfl,fun i h => if_neg (by omega)⟩
  | succ t ih =>
    dsimp only at ih ⊢
    constructor
    · rw [run,run,step,step,show j+↑(t+1)-1=j+↑t by omega,ih.1,
        ih.2 _ (by omega),ih.2 _ (by omega)]
      simp [localRule]
    intro i hi
    rw [run,run,step,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

theorem retained (w : Bits) (n t : Nat) :
    let x := run (code.row w) (8*(n+1)+7)
    let z := Five.Stock.flip x (site n-1)
    let i := ray n+↑(8*(n+1)+7+t)
    run z t i=(!run x t i) ∧ ∀k>i,run z t k=run x t k := by
  dsimp only
  rw [show ray n+↑(8*(n+1)+7+t)=site n-1+↑t by unfold ray site;omega]
  exact forever _ _ _

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
