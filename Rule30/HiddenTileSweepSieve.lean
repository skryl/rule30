import Rule30.HiddenTileSweepTrace

/-! For shortfall one, the report is 170 ticks before cutoff.
For each of the last 164 ticks, one of the first seven detector
bits conflicts with the actual inverse history. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (clockPair mark)
open Restart (stripe)

def target : Nat := 0x1555555555555555555555555555555555555555555
def first : Nat := 0x30c7c058ea8ec752c2158bad4a7f000c4f960a43129

def close (n p : Nat) :=
  p%2^170+2^170*(clockPair (17-n%17)%4)

def veto (n p : Nat) := ¬∀ i : Fin 7, p.testBit (n+i.val)=mark.testBit i.val
instance (n p : Nat) : Decidable (veto n p) := by unfold veto;infer_instance

def check : Nat → Nat → Bool
  | 0, p => decide (p%2^170=target ∧ veto 0 p)
  | n+1, p =>
    let q := close (n+1) p
    decide (q%2^170=p%2^170 ∧ (q >>> 170)%4=clockPair (17-(n+1)%17)%4 ∧ veto (n+1) p) &&
      check n (tick q)

set_option maxRecDepth 4096
theorem checked : check 163 first=true := by decide +kernel

theorem goal : ∀ i : Fin 170, stripe (-↑i.val-1)=target.testBit (170-i.val-1) := by
  decide +kernel

theorem phases {t n : Nat} (a : (t+n)%17=0) : clockPair (17-n%17)=clockPair t := by
  unfold clockPair clock
  rw [show (17-n%17)%17=t%17 by omega]

theorem history {y : Row} {t n p : Nat} (a : (t+n)%17=0)
    (l : ∀ i : Int, -170≤i → i<0 → y i=stripe i) (ok : check n p=true) :
    Across clockPair y t n 170 p ∧
      ∀ u, u≤n → ∃ v, Across clockPair y (t+n-u) u 170 v ∧ veto u v := by
  induction n generalizing p t with
  | zero =>
    rw [check,decide_eq_true_eq] at ok
    have g : Across clockPair y t 0 170 p := by
      intro i hi
      rw [view,Restart.rewind,l _ (by omega) (by omega),goal ⟨i,hi⟩,←ok.1,
        Nat.testBit_mod_two_pow,decide_eq_true (by omega : 170-i-1<170),Bool.true_and]
    refine ⟨g,?_⟩
    intro u hu
    rw [show u=0 by omega,Nat.add_zero,Nat.sub_zero]
    exact ⟨_,g,ok.2⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨b,c,d⟩,e⟩ := ok
    obtain ⟨x,z⟩ := ih (t:=t+1) (by omega) e
    rw [phases a] at c
    have g := previous x b c
    refine ⟨g,?_⟩
    intro u hu
    by_cases l : u≤n
    · rw [show t+(n+1)=t+1+n by omega]
      exact z u l
    rw [show u=n+1 by omega,show t+(n+1)-(n+1)=t by omega]
    exact ⟨_,g,d⟩

theorem reject {x y : Row} {T : Nat}
    (a : T%17=0) (l : 170≤T)
    (s : ∀ i : Int, -170≤i → i<0 → y i=stripe i)
    (z : ∀ i, i< -(↑T:Int) → x i=Restart.under clockPair 0 T y i)
    (h : ∀ r, r<T-34 → Strip (Ruler.frame x r) (-↑T) 2 (clockPair r))
    (t : Nat) (lo : T-163≤t) (hi : t≤T) :
    ¬Curtain.detector.fires (run x t) := by
  have f := history (t:=T-163) (by rw [show T-163+163=T by omega,a]) s checked
  obtain ⟨v,g,d⟩ := f.2 (T-t) (by omega)
  rw [show T-163+163-(T-t)=t by omega] at g
  intro bad
  rw [Curtain.fires] at bad
  apply d
  intro i
  let j := 169-(T-t)-i.val
  have b := bad i.val (by omega)
  rw [show (-170:Int)-↑t+↑i.val= -↑T-↑j-1 by unfold j;omega,
    trace z h t (T-t) (by omega) j (by unfold j;omega),g _ (by unfold j;omega),
    show 170-j-1=T-t+i.val by unfold j;omega] at b
  exact b

end Rule30.HiddenTile.Sweep
