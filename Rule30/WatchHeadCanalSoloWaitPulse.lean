import Rule30.WatchHeadCanalSoloWaitTable

/-! A 22-cell contact on the very same socket reaches B001. -/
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

def verify (m z : Nat) : Nat → Nat → List Nat → Bool
  | n,w,[] => decide (m≤n) && Packet.agree m w z
  | n,w,l::ls =>
    Steer.Cone.anyOf (22+n) (join 1 22 0xc2ce6 w) 11 (12+l)
      [join 1 12 0x30b (Armed.advance w)] &&
      verify m z l (Armed.advance w) ls

variable {x : Row} {j : Int} {n w m z : Nat} {ls : List Nat}

theorem verifyOk (h : Prefix x j n w) (v : verify m z n w ls=true) :
    Prefix (run x (11*ls.length)) (j+↑ls.length) m z := by
  induction ls generalizing x j n w with
  | nil =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
    simpa only [List.length_nil,Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
      using h.shorten v.1 v.2
  | cons l ls ih =>
    simp only [verify,Bool.and_eq_true] at v
    have e : Prefix (run x 11) (j+1) l (Armed.advance w) := h.forced v.1
    rw [List.length_cons,show 11*(ls.length+1)=11+11*ls.length by omega,
      run_add,Int.natCast_succ,show j+(↑ls.length+1)=j+1+↑ls.length by omega]
    exact ih e v.2

def key := 0x2e2047
def Signal (x : Row) (j : Int) := Port x j 22 key
def contact := join 1 92 socket key
def sizes := [111,107,101,97,91,88,82,76,72,64,59,51,35]

theorem packet : verify 35 (Retry.slot true) 114 contact sizes=true := by decide +kernel

theorem Waiting.send (h : Waiting x j) (e : Signal x j) :
    Retry.Ready (run x 143) (j+13) true := verifyOk (h.read e) packet

theorem Waiting.report (h : Waiting x j) (e : Signal x j) (l : 137≤j) :
    Alarm x := Retry.later ((h.send e).report (by omega))

theorem Signal.high (h : Signal x j) : x (j+92)=true := by
  have p := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at p
  exact p.symm.trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
