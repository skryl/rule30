import Rule30.CouplerFreshStream

/-! Every finite part can use blank exteriors. A coherent infinite
schedule gives a single row with the same blank right exterior. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 300000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

variable {op : Op} {D : Data}

def seed (D : Data) : State :=
  ⟨Triple.start D.top D.middle D.bottom,D,130,65,alive (Archive.literal D.top D.middle D.bottom) 0⟩

def Bound (p : Plan) (n : Nat) : Nat :=
  match n with
  | 0 => 195
  | k+1 => Bound p k+78*((p k).minimum+2^(p k).width)+horizon (-1) (2^(p k).width)+403

theorem limit (d : Data) (p : Plan) (n : Nat) :
    (chain (seed d) p n).bound≤Bound p n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨k,t,e,f,⟨_,l,_,g⟩,_⟩ := (nextTurn (seed d) p n).2.2
    rw [Bound]
    unfold State.bound elapsed shift at *
    omega

theorem installed (d : Data) (p : Plan) :
    Near (stream (seed d) p) (Triple.start d.top d.middle d.bottom) 195 := by
  intro i l
  exact (initial (seed d) p 0 i l).symm

theorem exterior (d : Data) (p : Plan) (n : Nat) :
    (∀j : Int,j< -(Bound p n:Int) → finite (seed d) p n j=false) ∧
      Near (finite (seed d) p n) (Triple.start d.top d.middle d.bottom) 195 ∧
      ∀j : Int,50≤j → finite (seed d) p n j=false := by
  have g : 195≤(chain (seed d) p n).bound := by
    have l := increases (seed d) p (show 0≤n by omega)
    rw [show (chain (seed d) p 0).bound=195 from rfl] at l
    omega
  have m : Near (finite (seed d) p n) (Triple.start d.top d.middle d.bottom) 195 := by
    intro i l
    rw [finite,if_pos (by omega),installed d p _ l]
  refine ⟨fun j l=>?_,m,fun j l=>?_⟩
  · have z := limit d p n
    rw [finite,if_neg (by omega)]
  rw [m j (by omega)]
  exact Triple.blank (Drive.field Triple.loop) _ _ _ _ l

theorem forever (d : Data) (p : Plan) :
    ∃(x : Row) (T S : Nat → Nat),Near x (Triple.start d.top d.middle d.bottom) 195 ∧
      T 0=130 ∧ S 0=65 ∧ (∀j : Int,50≤j → x j=false) ∧ ∀k,Play x d p T S k := by
  refine ⟨stream (seed d) p,times (seed d) p,offsets (seed d) p,
    installed d p,rfl,rfl,fun j l=>?_,play (seed d) p⟩
  rw [installed d p j (by omega)]
  exact Triple.blank (Drive.field Triple.loop) _ _ _ _ l

theorem bounded (d : Data) (p : Plan) (n : Nat) :
    ∃(x : Row) (T S : Nat → Nat),Near x (Triple.start d.top d.middle d.bottom) 195 ∧
      T 0=130 ∧ S 0=65 ∧ (∀j : Int,50≤j → x j=false) ∧
      (∀j : Int,j< -(Bound p n:Int) → x j=false) ∧ ∀k<n,Play x d p T S k := by
  have g := exterior d p n
  exact ⟨finite (seed d) p n,times (seed d) p,offsets (seed d) p,g.2.1,rfl,rfl,
    g.2.2,g.1,fun _ h=>finitePlay _ _ h⟩

theorem outputs {p : Plan} {T S : Nat → Nat} (h : Play x D p T S n) :
    ∃u t, Range (p n) u t ∧ T (n+1)=T n+52*u+t+241 ∧ S (n+1)=S n+26*u+162 ∧
      let z := aim x (T n+52*u) (S n+26*u)
      run z t (-1)=(p n).value ∧
      Has (view (run z (t+78)) (-60)) ((p n).pair (p n).value) ∧
      Is (aim x (T (n+1)) (S (n+1))) ((p n).out (p n).value) := by
  have l := h.facts.2.2
  obtain ⟨u,t,a,b,g⟩ := h
  refine ⟨u,t,g.1,by unfold elapsed at a;omega,by unfold shift at b;omega,?_⟩
  have r := g.value
  rw [hold] at r
  dsimp only
  rw [later x (T n) (S n) (52*u) (26*u)]
  exact ⟨r.pins.1,r.2.1,l⟩

end Rule30.Coupler.Fresh
