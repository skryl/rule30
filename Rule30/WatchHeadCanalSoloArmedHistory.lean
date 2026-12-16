import Rule30.WatchHeadCanalSoloArmedStation

/-! Kernel replay of finite autonomous histories. Every 11 ticks
the input consumes twelve more cells of the initial cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

open Plan.Packed (join)
open Packet (agree evolve)

def advance (a : Nat) := evolve (join 1 22 0xc2ce6 a) 11 >>> 12
def openAt (w : Nat) := agree 32 w A || agree 32 w B

def valid (m b : Nat) : Nat → Nat → Nat → Bool
  | n,w,0 => decide (m≤n) && agree m w b
  | n,w,k+1 =>
    decide (32≤n) && openAt w &&
    Steer.Cone.anyOf (22+n) (join 1 22 0xc2ce6 w) 11 (12+(n-12))
      [join 1 12 0x30b (advance w)] &&
    valid m b (n-12) (advance w) k

variable {x : Row} {j : Int} {n w m b k : Nat}

theorem recorded (h : Prefix x j n w) (q : valid m b n w k=true) :
    Prefix (run x (11*k)) (j+↑k) m b ∧
    ∀u<k,Live (run x (11*u)) (j+↑u) := by
  induction k generalizing x j n w with
  | zero =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at q
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
    exact ⟨h.shorten q.1 q.2,fun _ l => by omega⟩
  | succ k ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at q
    have e : Prefix (run x 11) (j+1) (n-12) (advance w) := h.forced q.1.2
    have r := ih e q.2
    constructor
    · rw [show 11*(k+1)=11+11*k by omega,run_add,Int.natCast_succ,
        show j+(↑k+1)=j+1+↑k by omega]
      exact r.1
    intro u l
    cases u with
    | zero =>
      rw [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
      have v := q.1.1.2
      rw [openAt,Bool.or_eq_true] at v
      exact v.imp (h.shorten q.1.1.1) (h.shorten q.1.1.1)
    | succ u =>
      rw [show 11*(u+1)=11+11*u by omega,run_add,Int.natCast_succ,
        show j+(↑u+1)=j+1+↑u by omega]
      exact r.2 u (by omega)

theorem Prefix.early (h : Prefix x j n w) (q : valid m b n w k=true) (l : 11≤j)
    {r : Nat} (e : r<11*k) : run x r 0=beatAt j r 0 := by
  let u := r/11
  let d := r%11
  have a : r=11*u+d := by unfold u d;omega
  have c : d<11 := by unfold d;omega
  have g := (recorded h q).2 u (by omega)
  have z : run (run x (11*u)) d 0=run (Steer.wall (j+↑u)) d 0 :=
    light_cone (fun i _ _ => g.west _ (by omega))
  rw [a,run_add,z,Steer.run_wall]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
