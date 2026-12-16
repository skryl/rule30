import Rule30.QueueDialDuskGate

/-! A 13-cell aperture triggers at the first unequal pair on both jobs. The head data underneath are opposite at precisely the same absolute date and site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

theorem activated (p : CTS.Program) (w : Word) (n : Nat) (m : Bool) (v : Word)
    (y : flow p w n=m::v) (j : mask w=m) (u : n%3≠2) (l₀ : 81≤entry w n)
    (s : Nat) (l : s≤skips w n) :
    gate (seed p w) (Glide.next (stamp p w n) s+front w n*4)=true ↔ s=skips w n := by
  have a : flow p w n≠[] := by rw [y];simp
  rcases Nat.lt_or_eq_of_le l with e|rfl
  · have f : s<skips w n := e
    have g := deep w n
    unfold skips at f
    rw [along]
    have z := quiet p w n (entry w n+s) a (by omega) (by omega) (by omega)
    unfold earlyAt at z
    rw [z]
    simp [Nat.ne_of_lt e]
  rw [arrived]
  have h₁ := ahead w n
  have l₁ := Nat.lt_of_lt_of_le (deep w n) h₁
  have r := raw p w n m v y
  rw [actual _ _ _ u] at r
  have f := neighborBit p w n (target w n) a (by omega) l₁ (Nat.le_refl _)
  rw [j] at f
  have z : ∀x y b:Bool,(x==y)=b → (x ^^ (y ^^ b))=true := by decide
  rw [gate]
  change (early (stream p w) (mark p w n (target w n)) (front w n) ^^
    neighbor (seed p w) (earlyAt p w n (target w n)))=true ↔ _
  rw [f,z _ _ m r]
  simp

namespace Trial
local notation "machine" => Penta.Binary.source
variable (P : Penta.Tape) (k : Nat) (m : Bool)

def checkAt (s : Nat) := Glide.next (date P k) s+width k*4
def alarm (s : Nat) := gate (seed (machine P) (word k m)) (checkAt P k s)

theorem distant (w : Word) : 81≤entry w (command k) := by
  have l : 30≤command k := by unfold command copies;omega
  cases e : command k with
  | zero => omega
  | succ q =>
    have f := descent w (rank w q+1)
    have g := key w q
    unfold rank base cap at f
    unfold tap rank base at g
    rw [entry]
    omega

theorem firstGate (s : Nat) (l : s≤failed k) : alarm P k m s=true ↔ s=failed k := by
  obtain ⟨v,y⟩ := head P k m
  obtain ⟨h,_,_,q⟩ := equalControls P k m
  have u : command k%3≠2 := by rw [(parity k).1];decide
  have f := activated _ _ _ _ _ y (first k m) u (distant k _) s (Nat.le_trans l (Nat.le_of_eq q.symm))
  rw [equalDate,h,q] at f
  exact f

theorem opposite :
    T (seed (machine P) (word k true)) (checkAt P k (failed k)) ≠
      T (seed (machine P) (word k false)) (checkAt P k (failed k)) := by
  have f (b : Bool) :
      (T (seed (machine P) (word k b)) (checkAt P k (failed k)) ==
        sky (-↑(Penta.Path.lag (point P k))))=b := by
    have g := direct P k b
    unfold bitAt early stream point at g
    unfold checkAt point
    exact g
  intro e
  have h := f true
  rw [e,f false] at h
  exact Bool.false_ne_true h

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
