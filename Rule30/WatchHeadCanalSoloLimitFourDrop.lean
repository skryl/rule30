import Rule30.WatchHeadCanalSoloLimitFourTable

/-! A strictly decreasing quantity at successive empty B checks.
The argument uses only the literal 35 cells of each occurrence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def Miss (x : Row) (j : Int) := Has x j 35 B
def label (x : Row) (j : Int) := Plan.Packed.pack (fun i : Nat => x (j+35+i)) 5

variable {x : Row} {j : Int}

theorem low (x : Row) (j : Int) : label x j<32 := Plan.Packed.pack_lt _ _

theorem Miss.sourceBits (h : Miss x j) : Has x (j+2) 38 (source (label x j)) := by
  have b : Has x (j+2) 33 (B>>>2) := by
    intro i l
    rw [Nat.testBit_shiftRight,h _ (by omega)]
    congr 1;omega
  refine b.append (m:=5) ?_
  intro i l
  simp [label,Plan.Packed.pack_bit,l]
  congr 1;omega

theorem Miss.output (h : Miss x j) :
    ∃z,Has (run x 22) (j+24) 18 z ∧ descent (label x j) z=true := by
  let p := label x j
  have c : valid p (rows p)=true := checked ⟨p,low _ _⟩
  rw [valid,Bool.and_eq_true] at c
  obtain ⟨y,m,b⟩ := Steer.Cone.choices h.sourceBits c.1
  obtain ⟨r,e,rfl⟩ := List.mem_map.mp m
  have v := List.all_eq_true.mp c.2 r e
  rw [Bool.and_eq_true] at v
  obtain ⟨z,g,u⟩ := Steer.Cone.choices b v.1
  rw [←run_add,show j+2+↑(11:Nat)+↑(11:Nat)=j+24 by omega] at u
  exact ⟨z,u,List.all_eq_true.mp v.2 z g⟩

theorem Miss.project (h : Miss x j) {z : Nat} (v : Has x (j+22) 18 z) :
    (z &&& 8191)=0x3aa ∧ ((z>>>13) &&& 31)=label x j := by
  constructor
  · have k : 0x3aa=(B>>>22) &&& ones 13 := by decide +kernel
    rw [k,show 8191=ones 13 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit]
    by_cases l : i<13
    · rw [v i (by omega),h _ (by omega)];congr 2;omega
    simp [l]
  rw [show 31=ones 5 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [label,Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit,Plan.Packed.pack_bit]
  by_cases l : i<5
  · rw [v _ (by omega)]
    simp [l]
    congr 1;omega
  simp [l]

theorem Miss.drop (h : Miss x j) (g : Miss (run x 22) (j+2)) :
    rank (label (run x 22) (j+2))<rank (label x j) := by
  obtain ⟨z,v,w⟩ := h.output
  rw [show j+24=j+2+22 by omega] at v
  have k := g.project v
  simpa [descent,k.1,k.2] using w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
