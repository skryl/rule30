import Rule30.CouplerEchoResult

/-! A diagnostic overwrite of the computed site alone. With the
top contact high, toggling the NAND wire reverses the outcome in
both directions, independent of the exterior. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)
open Packet

def toggle (x : Row) : Row := fun j => if j=29 then !(x j) else x j

theorem toggled (x : Row) :
    toggle x 29=(!(x 29)) ∧ ∀ i : Int, i≠29 → toggle x i=x i := by
  simp [toggle]

variable {x : Row}

theorem enable (h : Nand.Gate x 0 true true true) :
    trace (toggle (run x 2)) 0 4 72 ∧
    Queue.Tower.Sentry.Canal.Pulse (run (toggle (run x 2)) 72) 0 := by
  have e : toggle (run x 2) (0+29)=true := by
    rw [toggle,if_pos (by decide),h.compute.2];rfl
  exact (h.compute.1.free (fun i l => (toggled _).2 _ (by omega)) e).fire e

private theorem tail (h : Nand.Gate x 0 true true false) :
    run x 2 30=false ∧ run x 2 31=true := by
  have e : x 28=false := (h.2 27 (by decide)).symm
  have f : x 29=true := h.contacts.2
  have g : x 30=false := (h.2 29 (by decide)).symm
  have t : x 31=true := h.contacts.1
  have y : step x 29=true := by
    change localRule (x 28) (x 29) (x 30)=true
    rw [e,f,g];rfl
  have z : step x 30=false := by
    change localRule (x 29) (x 30) (x 31)=false
    rw [f,g,t];rfl
  have w : step x 31=true := by
    change localRule (x 30) (x 31) (x 32)=true
    rw [g,t];rfl
  change localRule (step x 29) (step x 30) (step x 31)=false ∧
    localRule (step x 30) (step x 31) (step x 32)=true
  rw [y,z,w];exact ⟨rfl,rfl⟩

theorem disable (h : Nand.Gate x 0 true true false) :
    Lower (toggle (run x 2)) 0 4 ∧ Off (toggle (run x 2)) 0 := by
  let y := toggle (run x 2)
  have l : Lower y 0 4 := by
    intro i
    rw [show y (0-↑i)=run x 2 (0-↑i) from (toggled _).2 _ (by omega),h.compute.1.1]
  have f : Has y 1 31 0x418b50c7 := by
    intro i u
    by_cases r : i<28
    · have s : ∀ j : Fin 28, (0x418b50c7:Nat).testBit j.val=(0x18b50c7:Nat).testBit j.val :=
        by decide +kernel
      rw [s ⟨i,r⟩,show y (1+↑i)=run x 2 (1+↑i) from (toggled _).2 _ (by omega)]
      exact h.compute.1.2.1 i r
    rcases show i=28 ∨ i=29 ∨ i=30 by omega with rfl|rfl|rfl
    · change false=toggle (run x 2) 29
      rw [(toggled _).1,show run x 2 29=true from h.compute.2];rfl
    · change false=toggle (run x 2) 30
      rw [(toggled _).2 _ (by decide),(tail h).1]
    change true=toggle (run x 2) 31
    rw [(toggled _).2 _ (by decide),(tail h).2]
  exact ⟨l,(closed l (show Duo.sleepWord.holds y 0 from ⟨32,by decide,f⟩) Duo.sleepOK).1⟩

variable (q : Loop.Setup) (b : Bool)

def altered := toggle (run (start q true b) (Loop.span q+2))

def film (t : Nat) : Row :=
  if t<Loop.span q+2 then run (start q true b) t
  else run (altered q b) (t-(Loop.span q+2))

theorem physical (u : Nat) (l : u≤266) :
    run (altered q b) u 0=run (toggle (run (plate q.k true b) 2)) u 0 := by
  apply light_cone
  intro i g _
  rw [altered,toggle,toggle,launched _ _ _ _ _ (by omega)]

theorem edit :
    let x := start q true b
    let D := Loop.span q+2
    run x D 29=(!b) ∧ film q b D 29=b ∧
    (∀i, i≠29 → film q b D i=run x D i) ∧
    (∀t<D, film q b t=run x t) ∧ (∀u, film q b (D+u)=run (altered q b) u) := by
  have z : run (start q true b) (Loop.span q+2) 29=(!b) := by
    rw [(wire q true b).2.2,Bool.true_and]
  dsimp only
  refine ⟨z,?_,?_,?_,?_⟩
  · rw [film,if_neg (by omega),Nat.sub_self,run,altered,(toggled _).1,z,Bool.not_not]
  · intro i e
    rw [film,if_neg (by omega),Nat.sub_self,run,altered,(toggled _).2 _ e]
  · intro i e
    rw [film,if_pos e]
  intro u
  rw [film,if_neg (by omega),Nat.add_sub_cancel_left]

end Rule30.Coupler.Echo
