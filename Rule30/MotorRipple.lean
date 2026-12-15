import Rule30.MotorRippleOrbit

/-!
Each visit sends a bit to the next one, even deep in the initially
blank half-line. There is a sensitive site at every tick from launch
through completion of the counter. These single-cell changes are
separate diagnostics. Grow.alarm concerns the two ordinary orbits.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
open Rotor.Front (shift)
open Rotor.Front.Pair
open Signal (heard matchAt)
open Grow (commands value rounds launch input writeTime)

theorem literal :
    line false 200=false ∧ line true 200=true ∧ ∀ i≠200, line false i=line true i :=
  source.input commands

def endRow (q : Nat) (b : Bool) := run (launch q b) (writeTime q)

theorem final_lead (q : Nat) : Lead (endRow q true) (endRow q false) (Grow.read q) := by
  have h := (finite_lead q).follows (finite q)
  rw [(endpoint q).1,(endpoint q).2] at h
  exact h

/-- The tail beyond one cell past the transmitted bit is entirely
unrestricted, also for the receiver and its test at site zero. -/
theorem arrives (q : Nat) {x : Row} (h : Lead (endRow q true) x (Grow.read q)) : heard x := by
  let P := port (rounds q) (wait q)
  have l : Low x (clock (rounds q) 1 (wait q)) P (wait q) := by
    intro i hi
    exact (h.1 i (by unfold Grow.read address pin target;unfold P at hi;omega)).trans
      (restored commands (rounds q) 1 (wait q) 2 (by decide) _ hi)
  have r := at_read commands (rounds q) (value false) q
  rw [Grow.growth,show value false+rounds q=target q by
    unfold value rounds target;simp;omega] at r
  change Compass.Record (target q) (shift (endRow q false) (P+1)) at r
  have eq : ∀ i≤Grow.read q+1, x i=endRow q false i := by
    intro i hi
    have a := final_lead q
    by_cases b : i<Grow.read q
    · exact (h.1 i b).trans (a.1 i b).symm
    rcases show i=Grow.read q ∨ i=Grow.read q+1 by omega with e|e
    · rw [e,h.2.1,a.2.1]
    rw [e,h.2.2,a.2.2]
  have record : Compass.Record (target q) (shift x (P+1)) := by
    have pos : target q≠0 := by unfold target;omega
    rw [Compass.Record,Compass.form,Compass.gap,if_neg pos,if_neg pos] at r ⊢
    refine ⟨?_,?_,0,by decide,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · intro i lo hi
      rw [shift,eq _ (by unfold Grow.read address pin;unfold P;omega)]
      exact r.1 i lo hi
    intro i hi
    change i<5 at hi
    rw [shift,eq _ (by unfold Grow.read address pin;unfold P;omega)]
    exact r.2.1 i hi
  exact (detection l (read_drive (rounds q) q record (Nat.le_refl _))
    (room (rounds q) _)).mpr (decide_eq_true rfl)

theorem sensitivity (q i : Nat) (t : Fin 10) (lt : i<length q) :
    ¬heard (launch q true) ∧ heard (change (launch q true) (input q) i t) := by
  have h := (finite q).after_edit lt (Nat.le_refl _) t
  rw [(endpoint q).1,(endpoint q).2] at h
  obtain ⟨s,hit⟩ := arrives q h
  exact ⟨(Grow.edited q).1,writeTime q-instant i t+s,(Signal.delay _ _).mpr hit⟩

/-- At every integer tick up to and including the read, a single
flip at distance at most three from the moving bit changes silence
forever into an eventual physical 100 signal at lags 0,1,11. -/
theorem any_tick (q u : Nat) (le : u≤writeTime q) :
    ¬heard (launch q true) ∧
    heard (Loop.flipAt true (input q+↑(u/10)+tap ⟨u%10,by omega⟩) (run (launch q true) u)) := by
  let i := u/10
  let t : Fin 10 := ⟨u%10,by omega⟩
  have e : instant i t=u := by unfold instant i t;dsimp;omega
  have a := (endpoint q).1
  by_cases off : i<length q
  · simpa only [change,e] using sensitivity q i t off
  have z : t=0 := by apply Fin.ext;unfold t;unfold i at off;dsimp;omega
  rw [show (⟨u%10,by omega⟩ : Fin 10)=0 from z,show tap 0=0 by rfl,Int.add_zero,
    show u/10=length q by unfold i at off;omega,
    (endpoint q).2,show u=writeTime q by unfold i at off;omega]
  exact Grow.edited q

/-- Arbitrarily long sequences of entire visits take place beyond
the last initially nonblank site, before either signal can occur. -/
theorem blank_chain (m : Nat) :
    ∃ q k : Nat, k+m<length q ∧
      (∀ b : Bool, ∀ i≥input q+↑k-2, launch q b i=false) ∧
      (∀ b : Bool, ∀ j≤m,
        visit (run (launch q b) (10*(k+j))) (input q+↑(k+j:Nat)) b) ∧
      (∀ b : Bool, ∀ t≤10*(k+m+1), ¬matchAt (launch q b) t) ∧
      heard (launch q false) ∧ ¬heard (launch q true) := by
  let q := m+1
  let k := m+232
  have small : k+m<length q := by unfold length q k rounds;omega
  refine ⟨q,k,small,?_,fun b j le => (every q b _ (by omega)).1,?_,
    (Grow.alarm _ _).mpr rfl,(Grow.edited _).1⟩
  · intro b i hi
    exact Grow.blank q b _ (by unfold k at hi;omega)
  intro b t ht
  apply Grow.early
  unfold Grow.delivery
  have := (endpoint q).1
  omega

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
