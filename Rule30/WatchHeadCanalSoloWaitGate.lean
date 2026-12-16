import Rule30.WatchHeadCanalSoloRetryResult

/-! A 92-cell listening state, moving east by two cells per 22 ticks.
Every continuation beyond a listed word returns to the same state. -/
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

def bridge := 0x3542ff139c3f7ff2a9c7f2a
def socket := 0xe042ff139c3f7ff2a9c7f2a
def Waiting (x : Row) (j : Int) := Prefix x j 92 socket
def Port (x : Row) (j : Int) (n w : Nat) := Has x (j+↑(92:Nat)) n w

def codes : List (Nat × Nat) :=
  [(2,2),(3,1),(4,15),(5,16),(5,19),(5,20),(5,23),
    (6,12),(6,32),(6,36),(6,37),(7,4),(7,69)]

def Miss (x : Row) (j : Int) := ∃p∈codes, Port x j p.1 p.2
def Ticket (p : Nat × Nat) := Steer.Cone.anyOf (22+(92+p.1))
  (join 1 22 0xc2ce6 (join 1 92 socket p.2)) 11 (12+92) [join 1 12 0x30b bridge]

theorem back : Check 92 bridge 92 [socket] := by decide +kernel
theorem guards : codes.all Ticket=true := by decide +kernel

variable {x : Row} {j : Int} {n w : Nat}

theorem Waiting.read (h : Waiting x j) (e : Port x j n w) :
    Prefix x j (92+n) (join 1 92 socket w) := ⟨h.west,h.packet.append e⟩

theorem Waiting.middle (h : Waiting x j) (e : Miss x j) :
    Prefix (run x 11) (j+1) 92 bridge := by
  obtain ⟨p,q,r⟩ := e
  exact (h.read r).forced (List.all_eq_true.mp guards p q)

theorem Waiting.next (h : Waiting x j) (e : Miss x j) :
    Waiting (run x 22) (j+2) := by
  rw [show (22:Nat)=11+11 by decide,run_add,show j+2=j+1+1 by omega]
  exact (h.middle e).forced back

theorem blank (h : Port x j 2 2) : Miss x j :=
  ⟨(2,2),by decide,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
