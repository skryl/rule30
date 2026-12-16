import Rule30.WatchHeadCanalSoloWaitResult

/-! Certify a step by expanding only the uncertain right edge.
The full lower portion is computed once, even for a very wide strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

def tail (w n : Nat) := w >>> (n-22)
def stage (n w m : Nat) :=
  decide (32≤n) && agree 32 w A &&
    Steer.Cone.test 22 (tail w n) 11 (m+12-n) &&
    agree (m+12-n) (Packet.evolve (tail w n) 11) (rawStep w >>> (n-12))

variable {x : Row} {j : Int} {n w m : Nat}

theorem grow (h : Prefix x j n w) (e : stage n w m=true) :
    Prefix (run x 11) (j+1) m (rawStep w) := by
  simp only [stage,Bool.and_eq_true,decide_eq_true_eq] at e
  have l := e.1.1.1
  have lower := Wait.stepCone h l e.1.1.2
  have cut : Has x (j+↑n-22) 22 (tail w n) := by
    intro i hi
    rw [tail,Nat.testBit_shiftRight,h.packet _ (by omega)]
    congr 1;omega
  have upper := (Steer.Cone.sound cut e.1.2).replace (Nat.le_refl _) e.2
  refine ⟨lower.west,?_⟩
  intro i hi
  by_cases u : i<n-12
  · exact lower.packet i u
  have a := upper (i-(n-12)) (by omega)
  rw [Nat.testBit_shiftRight,show n-12+(i-(n-12))=i by omega,
    show j+↑n-22+↑(11:Nat)+↑(i-(n-12))=j+1+↑i by omega] at a
  exact a

def endWidth : Nat → List Nat → Nat
  | n,[] => n
  | _,m::ls => endWidth m ls

def path (r : Nat) : Nat → Nat → List Nat → Bool
  | _,_,[] => true
  | n,w,m::ls => decide (r≤n) && stage n w m && path r m (rawStep w) ls

theorem roll_first (w k : Nat) : roll w (k+1)=roll (rawStep w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [roll,ih,roll]

theorem follow {r : Nat} {ls : List Nat} (h : Prefix x j n w) (g : path r n w ls=true) :
    Prefix (run x (11*ls.length)) (j+↑ls.length) (endWidth n ls) (roll w ls.length) ∧
    ∀i<ls.length,Prefix (run x (11*i)) (j+↑i) r (roll w i) := by
  induction ls generalizing n w x j with
  | nil => exact ⟨by simpa [run,endWidth,roll],fun i b => by simp at b⟩
  | cons m ls ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨z,b⟩ := ih (grow h g.1.2) g.2
    constructor
    · rw [List.length_cons,show 11*(ls.length+1)=11+11*ls.length by omega,
        run_add,Int.natCast_succ,show j+(↑ls.length+1)=j+1+↑ls.length by omega,
        roll_first,endWidth]
      exact z
    intro i l
    cases i with
    | zero =>
      rw [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero,roll]
      exact h.shorten g.1.1 (by simp [agree])
    | succ i =>
      rw [show 11*(i+1)=11+11*i by omega,run_add,Int.natCast_succ,
        show j+(↑i+1)=j+1+↑i by omega,roll_first]
      exact b i (by simp at l;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
