import Rule30.WatchHeadCanalSoloWaitGate

/-! The guard table is exact for the specified intermediate bridge.
It accepts 82 of the 128 possible seven-bit words. -/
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

def admit (w : Nat) := codes.any (fun p => Packet.agree p.1 w p.2)
def other : List Nat :=
  [0x0542ff139c3f7ff2a9c7f2a,0x5d42ff139c3f7ff2a9c7f2a,
   0x6542ff139c3f7ff2a9c7f2a,0x8542ff139c3f7ff2a9c7f2a,
   0x9d42ff139c3f7ff2a9c7f2a,0xb542ff139c3f7ff2a9c7f2a]

theorem omitted : ∀w : Fin 128,admit w.val=true ∨
    Check 99 (join 1 92 socket w.val) 92 other := by decide +kernel

theorem count : ((List.range 128).filter admit).length=82 := by decide +kernel

theorem distinct : ∀u∈other,∃i : Fin 92,u.testBit i.val ≠ bridge.testBit i.val := by
  intro u h
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨88,by decide +kernel⟩
  · exact ⟨87,by decide +kernel⟩
  · exact ⟨88,by decide +kernel⟩
  · exact ⟨88,by decide +kernel⟩
  · exact ⟨87,by decide +kernel⟩
  exact ⟨91,by decide +kernel⟩

variable {x : Row} {j : Int} {n w : Nat}

theorem matched (h : Port x j 7 w) (g : admit w=true) : Miss x j := by
  obtain ⟨p,e,r⟩ := List.any_eq_true.mp g
  have short : p.1 ≤ 7 := by
    simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨p,e,h.replace short r⟩

theorem exactGuard (h : Waiting x j) :
    Prefix (run x 11) (j+1) 92 bridge ↔ Miss x j := by
  refine ⟨fun f => ?_,h.middle⟩
  let b (i : Nat) := x (j+↑(92:Nat)+i)
  let u : Fin 128 := ⟨Plan.Packed.pack b 7,Plan.Packed.pack_lt _ _⟩
  have q : Port x j 7 u.val := by
    intro i l
    exact (show (Plan.Packed.pack b 7).testBit i=b i by simp [Plan.Packed.pack_bit,l])
  rcases omitted u with a|a
  · exact matched q a
  obtain ⟨z,e,r⟩ := (h.read q).next a
  obtain ⟨i,w⟩ := distinct z e
  exact False.elim (w ((r.packet _ i.isLt).trans (f.packet _ i.isLt).symm))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
