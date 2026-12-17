import Rule30.BobbinPinInstall

/-! The stationary 01 sensor uses the gate cell. A diagnostic flip reverses its verdict at the same deadline. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def Fires (z : Nat → Row) (t : Nat) := Watched.alarm.fires (z t)
def Reports (z : Nat → Row) (d : Bool) :=
  (d=false → Fires z due ∧ ∀ t,t<due → ¬Fires z t) ∧ (d=true → ∀ t,¬Fires z t)
def hub : Int := 41*↑count

theorem prior (a b : Bool) (t : Nat) (h : t<gate) :
    ¬Watched.alarm.fires (run (row a b) t) := by
  obtain ⟨_,_,_,g⟩ := before a b
  rw [row,CopperGuard.Two.hitAt]
  exact g _ (Nat.lt_trans h (show gate<trigger by unfold trigger;omega))

theorem mounted (x : Row) (h : Aligned (view x gate)) :
    Coupler.Panel (run x 2) hub ∧ run x 2 (hub+31)=x (point gate pin) := by
  obtain ⟨u,e⟩ := h.response
  have r (j : Int) : frame (view x gate) 2 j=run x 2 (point trigger j) := by
    have z : view x gate=Copper.place x (↑gate-base) := by
      funext i
      rw [view,point,Copper.place]
      congr 1;omega
    rw [frame,z,Copper.translate,point,trigger]
    congr 1;omega
  have d : point trigger (level-3-31)=hub := by unfold point hub base port;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have f := u.1 i
    rw [r,show point trigger (level-3-31-↑i)=hub-↑i by unfold point at *;omega] at f
    exact f
  · intro i l
    have f := u.2 i l
    rw [r,show point trigger (level-3-31+1+↑i)=hub+1+↑i by unfold point at *;omega] at f
    exact f
  rw [r,show point trigger (level-3)=hub+31 by unfold point at *;omega] at e
  exact e

theorem signal {z : Nat → Row} {d : Bool} (p : ∀ t,t<gate → ¬Fires z t)
    (r : ∀ k,z (gate+k)=run (z gate) k) (u : Aligned (view (z gate) gate))
    (e : view (z gate) gate pin=d) : Reports z d := by
  obtain ⟨h,v⟩ := mounted _ u
  have g := v.trans e
  have l := Copper.clean h.1 (n:=count) (by decide)
  have b : hub-41*↑count=0 := by unfold hub;omega
  have f : due=gate+(2+(72+129*count)) := by unfold due trigger;omega
  have m (k : Nat) : Fires z (gate+k) ↔ hit (run (z gate) k) (hub-41*↑count) := by
    rw [Fires,r,atZero,b]
  constructor
  · intro q
    obtain ⟨c,s⟩ := (Copper.announce h l (g.trans q)).1
    rw [f]
    refine ⟨(m _).mpr c,?_⟩
    intro t y
    by_cases o : t<gate
    · exact p _ o
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt o)
    exact fun a => s k (by omega) ((m k).mp a)
  intro q t
  by_cases o : t<gate
  · exact p _ o
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt o)
  rw [m]
  by_cases y : k<2
  · obtain ⟨_,_,_,c⟩ := l
    exact c k y
  rw [show k=2+(k-2) by omega,run_add]
  exact (h.block (g.trans q)).1 _ _

theorem ordinary (a b : Bool) : Reports (run (row a b)) (a && b) :=
  signal (prior a b) (fun _ => run_add ..)
    (by rw [physical];exact (assembled a b).1)
    (by rw [physical];exact (assembled a b).2)

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
