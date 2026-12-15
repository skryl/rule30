import Rule30.CompassBellCrestTempoFieldCarryLiltAfter

/-! A common pair of exterior words retains all edited and unedited
tests through the prescribed horizon. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Peal (Start atTurn deck radius reaches)

def agree (x y : Row) (j : Int) := ∀i,j≤i → x i=y i
variable {w : Word} {x y : Row} {j : Int} {n k d t : Nat}

theorem agree.run (h : agree x y j) (t : Nat) :
    agree (Rule30.run x t) (Rule30.run y t) (j+↑t) :=
  fun _ a => light_cone (fun _ g _ => h _ (by omega))

theorem agree.flip (h : agree x y j) (u : Int) (e : Bool) :
    agree (Duo.mark x u e) (Duo.mark y u e) j := by
  intro i l
  cases e
  · exact h _ l
  simp only [Duo.mark,if_true,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip]
  split
  · rename_i q
    subst u
    rw [h _ l]
  exact h _ l

theorem agree.trace (h : agree x y j) (k t : Nat) (e f : Bool) (l : j+↑(period*k)≤0) :
    agree (Tap.trace x k e f t) (Tap.trace y k e f t) (j+↑t) := by
  have a : Recur.gate x k 0=Recur.gate y k 0 := h.run _ _ l
  rw [Tap.trace,Tap.trace,a]
  split
  · exact h.run _
  split
  · have r := ((h.run (period*k+8614)).flip (-8696+119) e).run (t-(period*k+8614))
    rwa [show j+↑(period*k+8614)+↑(t-(period*k+8614):Nat)=j+↑t by omega] at r
  let u := delay (Recur.gate y k 0)
  have r := ((((h.run (period*k+8614)).flip (-8696+119) e).run u).flip
    (-8696+115+↑u) f).run (t-(period*k+8614+u))
  rw [show j+↑(period*k+8614)+↑u+↑(t-(period*k+8614+u):Nat)=j+↑t by unfold u;omega] at r
  exact r

theorem retained (h : Start w n) (e f : Bool) (d : Nat) (l : t≤reaches w d) :
    Tap.trace (Choral.fixed w d) (atTurn n) e f t Oak.station=
      Tap.trace (programRow w) (atTurn n) e f t Oak.station := by
  have g : agree (Choral.fixed w d) (programRow w) (-↑(radius (deck w) d)) := by
    intro i a
    rw [Choral.fixed,Choral.join,if_neg (by omega)]
    rfl
  have p := h.index
  apply g.trace _ _ _ _ (by unfold radius period;omega)
  unfold reaches radius period at l
  unfold Oak.station radius period
  omega

theorem hearsAt (h : Start w n) (e f : Bool) (d : Nat) (a : 10≤t) (l : t≤reaches w d) :
    hears (Tap.trace (Choral.fixed w d) (atTurn n) e f) t ↔
      hears (Tap.trace (programRow w) (atTurn n) e f) t :=
  congruent (fun i u => retained h _ _ _ (by omega))

theorem missedAt (h : Start w n) (e f : Bool) (d : Nat) (l : t≤reaches w d) :
    missed (Tap.trace (Choral.fixed w d) (atTurn n) e f) t ↔
      missed (Tap.trace (programRow w) (atTurn n) e f) t := by
  by_cases p : 447673≤t
  · rw [missed,missed,hearsAt h _ _ d (by omega) l,hearsAt h _ _ d (by omega) (by omega)]
  simp [missed,p]

theorem firstAt (h : Start w n) (e f : Bool) (d : Nat) :
    first (Tap.trace (Choral.fixed w d) (atTurn n) e f) (clock n) ↔ e=f := by
  have p := timing n
  have g := h.margin d
  rw [first,missedAt h _ _ _ (by omega),hearsAt h _ _ _ (by omega) (by omega),
    (active h).fire]
  have r : (Recur.flip true e f=true) ↔ e=f := by cases e <;> cases f <;> decide
  rw [r]
  exact ⟨And.left,fun v => ⟨v,(active h).previous _ _,fun i a =>
    fun r => (active h).early e f a ((missedAt h e f d (t:=i) (by omega)).mp r)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Lilt
