import Rule30.CopperAriaTune

/-! All-time physical moving parse from tick zero with literal heads on a shifted installation, including the contact pin. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Refrain (slack instant Step accepts)
variable (q : Socket) (d : Nat) (u : Word)

def launch (j : Nat) := q.period*instant (carrier q d u) q.prog u j
def film (t : Nat) : Row := fun i => frame (install q d u) t (i-Chant.base q)
def site (j : Nat) := (carrier q d u).tap (j+1)-Chant.base q+↑(launch q d u j)
def sensed (j : Nat) := run (install q d u) (launch q d u j) (site q d u j)

theorem trace (s : Nat) : film q d u (q.period*s)=(carrier q d u).row s :=
  funext (Chant.physical q (shadow d u) _)

theorem starts (a : d%8=4) : launch q d u 0=0 := by
  have e : slack (carrier q d u) 0=0 := Refrain.zero _ _ (fun i h => by
    rw [show i=0 by omega];exact aligned q d u a)
  rw [launch,instant,e,Queue.Binary.elapsed]
  change q.period*(age 0 u-age 0 u+0)=0
  rw [Nat.sub_self,Nat.zero_add,Nat.mul_zero]

theorem literal (j : Nat) (g : live q.prog u (j+1)) :
    (state q.prog u j).tape.head?=some (sensed q d u j) := by
  change _=some (film q d u (launch q d u j) ((carrier q d u).tap (j+1)))
  rw [launch,trace]
  have e := (Queue.Binary.reaches (p:=q.prog) (c:=carrier q d u) (w:=u) (k:=j)
      rfl (fun i l => g i (by omega))).2.1
  cases h : (state q.prog u j).tape with
  | nil => exact False.elim (g j (by omega) h)
  | cons b w =>
    rw [h] at e
    exact congrArg some (Refrain.raw _ e).symm

theorem actual (j : Nat) (g : live q.prog u (j+1)) :
    let c := carrier q d u
    let y := film q d u (launch q d u j)
    (∀i v,accepts c q.width y i v=true ↔ j=i ∧ v=(state q.prog u j).tape) ∧
      ∃n,0<n ∧ (∀w,Step c (shape q.prog) y w ↔ w=n) ∧
        launch q d u j+q.period*n=launch q d u (j+1) := by
  dsimp only
  rw [launch,trace]
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (p:=q.prog) (c:=carrier q d u) (w:=u) (k:=j)
    rfl (fun i h => g i (by omega))
  obtain ⟨n,a,h,r⟩ := Refrain.advance _ (loaded q d u) rfl g
  exact ⟨Refrain.parsed _ e l,n,a,h,by rw [←Nat.mul_add,r];rfl⟩

theorem pin (t : Nat) :
    run (install q d u) (q.period*t)
      ((carrier q d u).tap (q.command+1)-Chant.base q+↑(q.period*t))=
    (carrier q d u).row t ((carrier q d u).tap (q.command+1)) :=
  congrFun (trace q d u t) _

theorem placed :
    (carrier q d u).tap (q.command+1)-Chant.base q+↑q.tick=Chant.port q := by
  rw [rank _ _ _ (Nat.le_refl _)]
  exact Unison.atPort q

end Rule30.Copper.Aria
