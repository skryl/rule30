import Rule30.WatchHeadCanalSoloWaitHistory

/-! A finite history certificate covers every visit and every
intermediate bridge even for an unrestricted eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Packet (agree)

def laps (w k : Nat) := clear w (2*k) && agree 92 (roll w (2*k)) socket &&
  (List.range k).all (fun u =>
    agree 92 (roll w (2*u)) socket && agree 92 (roll w (2*u+1)) bridge)

def Returns (x : Row) (j : Int) (k : Nat) :=
  (∀u<k,Waiting (run x (22*u)) (visit j u) ∧ Miss (run x (22*u)) (visit j u)) ∧
  Waiting (run x (22*k)) (visit j k)

variable {x : Row} {j : Int} {m n w k : Nat}

theorem lapsOk (h : Prefix x j n w) (l : 92+24*k≤n) (e : laps w k=true) :
    Returns x j k := by
  simp only [laps,Bool.and_eq_true,List.all_eq_true,List.mem_range] at e
  have g := cone h (k:=2*k) (by omega) e.1.1
  have loc (u : Nat) : j+↑(2*u:Nat)=visit j u := by unfold visit;omega
  constructor
  · intro u v
    obtain ⟨b,c⟩ := e.2 u v
    have r := (g (2*u) (by omega)).shorten (by omega) b
    have q := (g (2*u+1) (by omega)).shorten (by omega) c
    rw [show 11*(2*u)=22*u by omega,loc] at r
    rw [show 11*(2*u+1)=22*u+11 by omega,run_add,Int.natCast_succ,←Int.add_assoc,loc] at q
    exact ⟨r,(exactGuard r).mp q⟩
  have r := (g (2*k) (by omega)).shorten (by omega) e.1.2
  rw [show 11*(2*k)=22*k by omega,loc] at r
  exact r

theorem Returns.prior (h : Returns x j k) (l : 137≤j) {t : Nat} (p : t<22*k) :
    run x t 0=beatAt j t 0 := by
  have u := before l (h.1 (t/22) (by omega)).1 (d:=t%22) (by omega)
  rwa [show 22*(t/22)+t%22=t by omega] at u

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
