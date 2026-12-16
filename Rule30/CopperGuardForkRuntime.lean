import Rule30.CopperGuardForkLatency

/-!
Every genuine macro command of an arbitrary cyclic tag program is
visible in the moving parse of this very same Rule 30 orbit.
When a later source halt occurs the moving parse loses its move,
even though the stationary dispatch alarm stays silent.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program halted)
open Queue.Binary (State parse Move)
open Queue.Fast (shape)
open Queue.Flare.Focus.Path (state live)
open Watched (alarm)

variable (p : Program) (w : Word)

def moving (b : Bool) (i : Nat) : Row :=
  fun z => Ruler.frame (initial p w b) (whenAt p w b i) (z-(socket p w).station)

theorem unfolded (b : Bool) (i : Nat) :
    let q := socket p w
    let v := input p w b
    moving p w b i=(q.sender v).row (q.strobe v i) := by
  funext z
  rw [moving,physical]
  rfl

theorem reads (b : Bool) (i : Nat) (e : live (program p) (input p w b) i) :
    let q := socket p w
    let c := q.sender (input p w b)
    let s := current p w b i
    State c s (stamp p w b i) ∧ parse c q.width (moving p w b i) i s.tape=true ∧
    ((∃ d,Move c (shape (program p)) (moving p w b i) d) ↔ ¬halted s) := by
  obtain ⟨a,r⟩ := (socket p w).genuine (input p w b) e
  dsimp only
  rw [unfolded]
  exact ⟨a,r,(Queue.Binary.transition _ ((socket p w).loaded _) a).1⟩

theorem advance (b : Bool) (i : Nat) (e : live (program p) (input p w b) (i+1)) :
    let q := socket p w
    let c := q.sender (input p w b)
    ∃ d, 0<d ∧ (∀ j,Move c (shape (program p)) (moving p w b i) j ↔ j=d) ∧
      whenAt p w b i+q.period*d=whenAt p w b (i+1) ∧
      State c (CTS.next (current p w b i)) (stamp p w b (i+1)) := by
  obtain ⟨_,k,g,r,h,l⟩ := (socket p w).advance (input p w b) e
  dsimp only
  rw [unfolded]
  rw [h] at l
  refine ⟨k,g,r,?_,l⟩
  rw [whenAt,Socket.time,Socket.time,←Nat.mul_add,h]

theorem drained :
    let q := socket p w
    let c := q.sender (input p w false)
    let x := moving p w false (stop p w)
    parse c q.width x (stop p w) []=true ∧ ¬∃ d,Move c (shape (program p)) x d := by
  obtain ⟨_,r,g⟩ := reads p w false _ (low p w)
  rw [show (current p w false (stop p w)).tape=[] from empty p w] at r
  exact ⟨r,fun e => g.mp e (empty p w)⟩

theorem arbitrary (i : Nat) (e : live p w i) :
    let q := socket p w
    let c := q.sender (input p w true)
    let s := state p w i
    let j := inner p w i
    let x := moving p w true j
    State c (lift s) (stamp p w true j) ∧ parse c q.width x j (encode s.tape)=true ∧
      ((∃ d, Move c (shape (program p)) x d) ↔ ¬halted s) ∧ q.tick<whenAt p w true j := by
  have z := high p w i e
  obtain ⟨u,r,g⟩ := reads p w true _ z
  rw [execute] at u r g
  rw [done] at g
  refine ⟨u,r,g,?_⟩
  rw [←(first p w true).1]
  exact (socket p w).earlier _ z (by unfold inner enter send cycle;omega)

theorem progress (i : Nat) (e : live p w (i+1)) :
    whenAt p w true (inner p w i)<whenAt p w true (inner p w (i+1)) :=
  (socket p w).earlier _ (high p w _ e) (by unfold inner;omega)

theorem terminal (i : Nat) (e : live p w i) (h : halted (state p w i)) :
    let q := socket p w
    let c := q.sender (input p w true)
    let j := inner p w i
    let x := moving p w true j
    parse c q.width x j []=true ∧ ¬(∃ d, Move c (shape (program p)) x d) ∧
    ¬alarm.eventually (initial p w true) := by
  obtain ⟨_,r,g,_⟩ := arbitrary p w _ e
  rw [show (state p w i).tape=[] from h] at r
  exact ⟨r,fun v => g.mp v h,fun ⟨a,z⟩ => silent p w a z⟩

end Rule30.Copper.GuardFork
