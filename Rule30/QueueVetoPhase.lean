import Rule30.QueueVetoPair

/-! The five possible first-contact phases produce just six possible
delays. Phase ten is the only one that needs more data than the contact. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

open Plan.Packed

/-- The known cells from b−35 to b+1 at the five possible phases. -/
def west (p : Nat) :=
  match p with
  | 0 => 0x179fcadef7
  | 3 => 0x15d9d839cb
  | 5 => 0x16f3f6f38c
  | 10 => 0x131f371178
  | _ => 0x15a1d1bb0d

def delay (p u : Nat) :=
  match p with
  | 0 => 12
  | 3 => 22
  | 5 => 20
  | 10 => if u.testBit 0 && (u.testBit 1 || u.testBit 2) then 28 else 15
  | _ => 14

def setup (p u : Nat) := (40,join 1 37 (west p) u)

def east (x : Row) (b : Int) := pack (fun i => x (b+2+↑i)) 3

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem sweep : ∀ p : Fin 13, clock p.val=false →
    ∀ u : Fin 8, inspectPair (setup p.val u.val) 28 (delay p.val u.val) 12=true := by
  decide +kernel

private theorem start (h : Lower x b a) (f : hit x b) :
    Has x (b-35) 37 (west (a%13)) := by
  have g : clock (a%13)=false := by simpa only [clock,Nat.mod_mod] using h.current.symm.trans f.1
  have bits : ∀ p : Fin 13, clock p.val=false →
      ∀ j : Fin 36, (west p.val).testBit j.val=ground p.val (35-j.val) := by decide +kernel
  intro i l
  by_cases k : i<36
  · rw [show b-35+↑i=b-↑(35-i:Nat) by omega,h.phase (Nat.mod_mod a 13).symm]
    exact bits ⟨a%13,by omega⟩ g ⟨i,k⟩
  rw [show b-35+↑i=b+1 by omega,f.2,show i=36 by omega]
  exact (by decide : ∀ p : Fin 13, (west p.val).testBit 36=true) ⟨a%13,by omega⟩

theorem lag (p u : Nat) : 12≤delay p u ∧ delay p u≤28 := by
  unfold delay
  split <;> first | omega | split <;> omega

theorem forced (h : Lower x b a) (f : hit x b) :
    record x (b-7) true (delay (a%13) (east x b)) := by
  have g : clock (a%13)=false := by simpa only [clock,Nat.mod_mod] using h.current.symm.trans f.1
  have r : Has x (b-35+↑(37:Nat)) 3 (east x b) := by
    intro i l
    rw [east,pack_bit]
    simp [l];congr 1;omega
  have k := sweep ⟨a%13,by omega⟩ g ⟨east x b,pack_lt _ 3⟩
  rw [show b-7=b-35+↑(28:Nat) by omega]
  exact tested (z:=setup (a%13) (east x b)) ((start h f).append r) (lag ..).2 k

end Rule30.QueueVeto.Contact
