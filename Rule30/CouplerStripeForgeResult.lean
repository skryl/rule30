import Rule30.CouplerStripeForgeView
import Rule30.CouplerStripeForgeRecur

/-! Start with a pulse or directly with the generated register.
Both descriptions give a single Rule 30 orbit with a finite patch
between identical periodic exteriors and arbitrarily late spacing
commands. Only the first addition has arithmetic semantics. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def prepared (n a b : Nat) := grown (initial n a b) n a
def boundary (n a b : Nat) := endAt n a b+4-fixed b
def Ongoing (x : Row) := ∀k : Nat,
  ∃t i m : Nat,k≤t ∧ k≤i ∧ 2*i+k<t ∧ k≤m ∧
    Mark (run x t) i true false ∧ Mark (run x (t+2)) i false false ∧
    Span (run x t) m ∧ Span (run x (t+2)) (m+2) ∧ ¬Span (run x (t+4)) (m+4)

theorem fromPulse (n a b : Nat) :
    let x := initial n a b
    Seed x n a b ∧ Rim x (boundary n a b) ∧
    First x (delay n a b) ∧ Contact (focus x (delay n a b)) n (a+b) ∧ Ongoing x := by
  have h := seed n a b
  exact ⟨h,rim n a b,(compute h).1,(compute h).2,recurs n a b⟩

theorem inputBody (n a b : Nat) :
    Near (prepared n a b) (Abacus.row n a b) (↑(Abacus.edge n b)-1) := by
  have h := (seed n a b).loaded
  have g := (enclosed n a b).1
  intro j l
  by_cases r : j≤0
  · exact (h.west _ r).trans (g.west _ r).symm
  by_cases s : j=1
  · rw [s]
    exact h.parity.trans g.parity.symm
  have k : 1+↑(b%2:Nat)≤↑(origin b)+(j-↑(origin b)) := by omega
  have u : j-↑(origin b)≤limit n := by unfold Abacus.edge at l;omega
  have a1 := (h.incoming _ k u).trans (g.incoming _ k u).symm
  rw [show (↑(origin b):Int)+(j-↑(origin b))=j by omega] at a1
  exact a1

theorem preparedRim (n a b : Nat) : Rim (prepared n a b) (boundary n a b) := by
  have c := charged n a
  have p := shiftedRim ((rim n a b).future (charge n a))
    (d:=charge n a) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at p
  exact p

theorem Ongoing.after {x : Row} {r : Nat} (h : Ongoing x)
    (g : Rim x r) (u : Nat) (p : u%2=0) :
    Ongoing (shift (run x u) u) := by
  intro k
  obtain ⟨t,i,_,l,f,w,_,a,_⟩ := h (k+u+3)
  let d := u/2
  let y := shift (run x u) u
  have z : Rim y r := by
    have q := shiftedRim (g.future u) (d:=u) (by omega) p
    rw [Nat.add_sub_cancel] at q
    exact q
  have c := shiftedMark a (d:=d) (by dsimp [d];omega)
  have e : run y (t-u)=shift (run x t) (2*↑d) := by
    unfold y
    rw [shifted,←run_add,show u+(t-u)=t by omega,show (↑u:Int)=2*↑d by dsimp [d];omega]
  rw [←e] at c
  let n := r+(t-u)-(2*(i-d)+2)
  have e1 : r+(t-u)=2*(i-d)+2+n := by dsimp [n];omega
  obtain ⟨a1,a2,a3⟩ := c.feedback (z.future _) e1
  have v := c.relay.2.2.2.2 rfl
  obtain ⟨_,v2,v3⟩ := v.feedback (n:=n+2) ((z.future _).future 2) (by omega)
  refine ⟨t-u,i-d,n,by omega,by dsimp [d];omega,by omega,by omega,c,?_⟩
  rw [show t-u+4=t-u+2+2 by omega,run_add _ (t-u+2),run_add _ (t-u)]
  exact ⟨v,a1,a3.mpr a2,fun j => Bool.false_ne_true (v2.symm.trans (v3.mp j))⟩

theorem fromRegister (n a b : Nat) :
    let x := prepared n a b
    Loaded x n a b ∧ Rim x (boundary n a b) ∧ Run x n a b ∧ Ongoing x := by
  have h := (seed n a b).loaded
  have c := charged n a
  have g : Ongoing (initial n a b) := recurs n a b
  exact ⟨h,preparedRim n a b,h.runSpec,g.after (rim n a b) (charge n a) (by omega)⟩

end Rule30.WriteChain.Forge
