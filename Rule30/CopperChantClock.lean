import Rule30.CopperChantBoard

/-! The normal moving parse coexists with physical raw heads up to the selected launch. No cell edits are required. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (q : Socket) (u : Word)

def moving (j : Nat) : Row := fun i => frame (board q u) (q.time u j) (i-base q)
def atSite (j : Nat) := (reader q u).tap (j+1)-base q+↑(q.time u j)
def raw (j : Nat) := run (board q u) (q.time u j) (atSite q u j)

theorem actual (j : Nat) : moving q u j=(reader q u).row (q.strobe u j) :=
  funext (physical q u _)

theorem simulation (j : Nat) (a : live q.prog u (j+1)) :
    let c := reader q u
    let x := moving q u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(state q.prog u j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape q.prog) x v ↔ v=t) ∧
        q.time u j+q.period*t=q.time u (j+1) := by
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (c:=reader q u) rfl
    (p:=q.prog) (w:=u) (k:=j) (fun i h => a i (by omega))
  obtain ⟨_,_,t,d,g,h,_⟩ := Queue.Binary.move (loaded q u) rfl a
  rw [actual]
  refine ⟨Queue.Binary.parsed _ e l,t,d,g,?_⟩
  rw [Socket.time,Socket.time,Socket.strobe,←Nat.mul_add,h]

theorem literal {j : Nat} (h : j≤q.command) (g : live q.prog u (j+1)) :
    (state q.prog u j).tape.head?=some (raw q u j) := by
  obtain ⟨a,w,r⟩ : ∃a w,(state q.prog u j).tape=a::w := by
    cases e : (state q.prog u j).tape with
    | nil => exact False.elim (g j (by omega) e)
    | cons a w => exact ⟨a,w,rfl⟩
  have d : age 0 u+q.strobe u j=age j (a::w) := by
    have z := (Queue.Binary.reaches (p:=q.prog) (c:=reader q u) (k:=j) (w:=u)
      rfl (fun i l => g i (by omega))).2.1
    rw [r] at z
    exact z
  rw [r,List.head?_cons]
  apply congrArg some
  change a=moving q u j ((reader q u).tap (j+1))
  rw [actual,tap _ _ h]
  change a=frame (seed q u) (q.clock.P*q.strobe u j) (q.clock.tap (j+1))
  have z : ∀i≥q.ray,seed q u i=q.clock.row (q.entry u) i := rail q u
  rw [Ruler.same z _ _ (Coupler.Copy.ordered q h),←q.clock.add,Socket.entry,Nat.add_assoc,d,
    GuardMarch.phase,←Nat.add_assoc,q.clock.stride,Socket.bias,
    GuardBank.adjusted _ _ _ (by omega)]
  cases a <;> simp [Bool.toNat] <;> omega

theorem site (e : q.time u q.command=q.tick) : atSite q u q.command=port q := by
  rw [atSite,e,tap _ _ (Nat.le_refl _)]
  have := pos q
  unfold stationAt Socket.ray at *
  omega

end Rule30.Copper.Chant
