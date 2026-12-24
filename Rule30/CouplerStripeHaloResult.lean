import Rule30.CouplerStripeHaloSplit
import Rule30.CouplerStripeHaloPins

/-! A one-cell change arbitrarily far from both ends leaves every
sample of a fixed eastern neighborhood unchanged. At an arbitrarily
late common time, identical spans feed different physical updates. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def probe (k : Nat) (q : Bool) := field (blocks k) false q (padTo 0 k)
def position (k : Nat) : Int := 25+12*↑(blocks k)
def limit (k : Nat) := endpoint (blocks k) (padTo 0 k)

theorem toggle (k : Nat) :
    let x := probe k false
    let y := probe k true
    let a := position k
    let r := limit k
    ↑k+1<a ∧ a+↑k<↑r ∧ Start x r ∧ Start y r ∧
    x a=false ∧ y a=true ∧ (∀j,j≠a → x j=y j) ∧ east x r k=east y r k := by
  have p : ↑k+1<position k := by unfold position blocks;omega
  have l : position k+↑k<↑(limit k) := by
    rw [position,limit,endpoint,padTo,List.length_replicate]
    omega
  have g (j : Int) (e : j≠position k) : probe k false j=probe k true j := by
    by_cases z : j=22+12*↑(blocks k)
    · rw [z,probe,probe,(pins _ _ _ _).1,(pins _ _ _ _).1]
    exact independent _ _ _ _ _ _ j z e
  refine ⟨p,l,start _ _ _ _,start _ _ _ _,(pins _ _ _ _).2,(pins _ _ _ _).2,g,?_⟩
  exact funext fun t => funext fun i =>
    tails (b:=↑(limit k)-↑k) (fun j e => g j (by omega)) t _ (by omega)

theorem contrast (k : Nat) :
    let x := probe k false
    let y := probe k true
    let n := limit k+2
    let t := clock k
    k<t ∧ Span (run x t) n ∧ Span (run y t) n ∧
    Span (run x (t+2)) n ∧ Span (run y (t+2)) (n+2) ∧
    ¬Span (run x (t+4)) (n+2) ∧ Span (run y (t+4)) (n+4) := by
  obtain ⟨a,_,_,_,b,_,c⟩ := twice k false false (padTo 0 k)
  obtain ⟨d,_,_,_,e,_,f⟩ := twice k false true (padTo 0 k)
  dsimp only
  rw [run_add (probe k false) (clock k) 2,run_add (probe k true) (clock k) 2,
    run_add (probe k false) (clock k) 4,run_add (probe k true) (clock k) 4]
  exact ⟨by unfold clock turns blocks;omega,a,d,b,e,fun h => Bool.false_ne_true (c.mp h),f.mpr rfl⟩

theorem ongoing (m : Nat) (b q : Bool) (v : Word) (k : Nat) :
    let x := field m b q v
    ∃t i n : Nat, k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤n ∧
      Mark (run x t) i true false ∧ Mark (run x (t+2)) i false false ∧
      Span (run x t) n ∧ Span (run x (t+2)) (n+2) ∧ ¬Span (run x (t+4)) (n+4) :=
  (start m b q v).again k

end Rule30.WriteChain.Halo
