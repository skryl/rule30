import Rule30.CouplerStripeFlowMergePulse

/-! Assuming that a positive arrival gap can never be shortened gives
two zero columns in one alternating region, and the ability to put
a matched pair of pulses at any sufficiently late date. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Scene (x z : Row) (a b : Int) (t g : Nat) : Prop where
  width : b=a+↑g
  apart : a+2≤b
  alt : Alt z
  early : z a=false
  late : z b=false
  strip : Stripe x z (b+1) t
  pulses : ∀u : Nat,t≤u → ∃y,Pulse x y a u ∧ Pulse x y b (u+g)

variable {x : Row} {i j : Int} {t g : Nat}

theorem Locked.scene (k : Locked x j i t g) (h : Beacon x j) (l : i+1<j)
    (v : 0<g) : ∃y z a b u,Scene y z a b u g := by
  let a := i+1+↑t
  let b := i+1+↑(t+g:Nat)
  obtain ⟨y,s,d⟩ := column x (i+1) (t+g)
  rw [show i+1+1=i+2 by omega] at s
  have c := inherits h s (by omega)
  have r : Locked y j i t g := by
    intro z f
    exact k z (fun u e => (f u e).trans (s u e))
  have e := r.dark c l d
  obtain ⟨u,p,w⟩ := light d c (by omega)
  obtain ⟨m,q⟩ := phaseSpec b
  have st := steady d w p m q
  have width : b=a+↑g := by unfold a b;omega
  have low : phaseRow b a=false := (st u (Nat.le_refl _) a (by omega)).symm.trans
    (e u (by omega))
  have apart : a+2≤b := by
    by_cases f : b=a+1
    · have f' := m a
      rw [←f,q,low] at f'
      contradiction
    omega
  refine ⟨y,phaseRow b,a,b,u,width,apart,m,low,q,st,?_⟩
  intro h' ge
  let n := h'-t
  have eq : h'=t+n := by unfold n;omega
  have r' := r.tail (y:=y) (fun _ _ => rfl) (r.straight c l d n)
    (by rw [line c l d];omega)
  have aa : site i n+1+↑(t+n:Nat)=a := by unfold site a;omega
  have bb : site i n+1+↑(t+n+g:Nat)=b := by unfold site b;omega
  rw [eq,←aa,←bb]
  apply r'.pulse c (by unfold site;omega)
  · rw [aa];exact e _ (by omega)
  · rw [aa,st _ (by omega) _ (by omega),m _,low];rfl
  · rw [bb];exact d _ (by omega)
  rw [bb,st _ (by omega) _ (by omega),m _,q];rfl

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
