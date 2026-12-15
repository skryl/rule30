import Rule30.CookQueue
import Rule30.CompassBellSignal

/-!
Transfer an entire spacetime event across two input stages of the
same recurrent moving orbit. A single translation works for all
the pixels of an arbitrary collision, including the surrounding debris.
-/

namespace Rule30.Cook.Scene
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open CTS (Program)

/-- Translate any rightward spacetime wedge by the same amount in
space and in time. The new origin can be required to be arbitrarily late. -/
def copies (x y : Row) : Prop := ∀ (t : Nat) (i : Int) (b : Nat),
    ∃ n : Nat, b ≤ n ∧ ∀ (d : Nat) (j : Int), i + ↑d ≤ j →
      run x (t+d) j = run y (t+n+d) (j+↑n)

theorem phases {x : Row} {s a : Nat} (r : Returns x s) (ha : s ≤ a) (c : Nat) :
    copies (frame x a) (frame x c) := by
  intro t i b
  obtain ⟨p,hp,g⟩ := r (i-↑t)
  have rep (k : Nat) (q : Nat) (hq : s ≤ q) (j : Int) (hj : i-↑t ≤ j) :
      frame x (q+p*k) j = frame x q j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,g _ (by omega) _ hj,ih]

  have h : c+b ≤ p*(c+b) := by simpa using Nat.mul_le_mul_right (c+b) hp
  let n := a+p*(c+b)-c
  refine ⟨n,by unfold n; omega,?_⟩
  intro d j hj
  have z := rep (c+b) (a+(t+d)) (by omega) (j-↑(t+d:Nat)) (by omega)
  rw [show a+(t+d)+p*(c+b) = c+(t+n+d) by unfold n; omega,
      Ruler.add x c,Ruler.add x a] at z
  unfold frame at z
  rw [show j-↑(t+d:Nat)+↑(t+n+d:Nat)=j+↑n by omega,Int.sub_add_cancel] at z
  exact z.symm

theorem queue (p : Program) (u v : Word) :
    copies ((Queue.code p).row u) ((Queue.code p).row v) := by
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  have h : ∀ j>Queue.stop p, (Queue.panel p).e.seed j=false := HeadSplit.above _ _
  exact phases (blank _ _ h) (Nat.zero_le _) _

theorem bell (p q : Target) (u v : Word) :
    copies (Bell.input p u) (Bell.input q v) := by
  simp only [Bell.input,Bell.install,Bell.encoded,Bell.row,HeadPilot.live]
  exact phases pilotReturns (Nat.zero_le _) _


theorem ring (u v : Word) : copies (Ring.code.row u) (Ring.code.row v) := by
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live]
  exact phases pilotReturns (Nat.zero_le _) _

/-- A clip of arbitrary finite duration and even unbounded width to
the right. Look across successive ordinary physical rows. -/
def clip (x : Row) (t : Nat) (i : Int) (height : Nat) :
    Fin height → Nat → Bool :=
  fun d k => run x (t+d.val) (i+k)

theorem replay {x y : Row} (h : copies x y) (t : Nat) (i : Int) (height b : Nat) :
    ∃ n ≥ b, clip x t i height = clip y (t+n) (i+↑n) height := by
  obtain ⟨n,hn,g⟩ := h t (i-height) b
  refine ⟨n,hn,?_⟩
  funext d k
  unfold clip
  rw [g _ _ (by omega),show i+↑k+↑n=i+↑n+↑k by omega]

/-- Any predicate on the values, including masks, disjunctions,
relative timing or an arbitrarily long family of possible clips. -/
def sees (test : (height : Nat) → (Fin height → Nat → Bool) → Prop) (x : Row) : Prop :=
  ∃ h t i, test h (clip x t i h)

variable (test : (height : Nat) → (Fin height → Nat → Bool) → Prop)

theorem transfer {x y : Row} (h : copies x y) (f : sees test x) : sees test y := by
  obtain ⟨l,t,i,e⟩ := f
  obtain ⟨n,_,r⟩ := replay h t i l 0
  exact ⟨l,t+n,i+n,r ▸ e⟩

theorem sameQueue (p : Program) (u v : Word) :
    sees test ((Queue.code p).row u) ↔ sees test ((Queue.code p).row v) :=
  ⟨transfer test (queue p u v),transfer test (queue p v u)⟩

theorem sameBell (p q : Target) (u v : Word) :
    sees test (Bell.input p u) ↔ sees test (Bell.input q v) :=
  ⟨transfer test (bell p q u v),transfer test (bell q p v u)⟩

theorem sameRing (u v : Word) :
    sees test (Ring.code.row u) ↔ sees test (Ring.code.row v) :=
  ⟨transfer test (ring u v),transfer test (ring v u)⟩

theorem noRepeat :
    ¬ (∀ w, Halts CTS.next CTS.halted (CTS.initial Queue.repeatOne w) ↔
        sees test ((Queue.code Queue.repeatOne).row w)) := by
  intro h
  apply Queue.diverges
  exact (h _).mpr ((sameQueue test _ _ _).mp ((h _).mp Queue.finishes))

end Rule30.Cook.Scene
