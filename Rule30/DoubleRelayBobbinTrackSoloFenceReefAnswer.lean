import Rule30.DoubleRelayBobbinTrackSoloFenceReefCases

/-! The same first pair of zeros announces both branches. The answer appears at exactly that site twelve ticks later. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Packet

structure Path (x : Row) (d : Int) (S : List Nat) : Prop where
  front : Front x d true
  packet : Slot x d 10 S

variable {x : Row} {d : Int} {S T : List Nat} {b : Bool} {n : Nat}

theorem Path.move (h : Path x d S) (e : check 9 0x79 6 10 10 3 S T=true) :
    Path (run x 6) (d-3) T := by
  have f : Has x (d-9) 9 0x79 := by
    intro i l
    rw [h.front.west _ (by omega),show d-9+↑i-d=(i:Int)-9 by omega]
    exact (show ∀j : Fin 9,(0x79:Nat).testBit j.val=stock (↑j.val-9)
      by decide +kernel) ⟨i,l⟩
  refine ⟨h.front.move,?_⟩
  rw [show d-3=d-↑(9:Nat)+↑(6:Nat) by omega]
  exact h.packet.pass f (by decide) e

theorem Path.twice (h : Path x d (band b)) :
    Path (run x 12) (d-6) (band b) := by
  have e := (h.move (stable b)).move (stable (!b))
  rw [Bool.not_not,←run_add,show d-3-3=d-6 by omega] at e
  exact e

theorem Path.retain (h : Path x d (band b)) (k : Nat) :
    Path (run x (12*k)) (d-6*↑k) (band b) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [show 12*(k+1)=12*k+12 by omega,show d-6*↑(k+1)=d-6*↑k-6 by omega,run_add]
    exact ih.twice

theorem Path.settle (h : Path x d (start b)) :
    Path (run x 24) (d-12) (band b) := by
  have m := ((h.move (firstMove b)).move (secondMove b)).move (thirdMove b)
  have a := m.move (stable (!b))
  rw [Bool.not_not,←run_add,←run_add,←run_add,show d-3-3-3-3=d-12 by omega] at a
  exact a

theorem Path.read (h : Path x d (band b)) : x (d+6)=b := by
  have f : ∀p,(band p).all (fun v => v.testBit 6 == p)=true := by decide +kernel
  obtain ⟨v,e,m⟩ := h.packet
  have l := beq_iff_eq.mp (List.all_eq_true.mp (f b) v e)
  exact (m 6 (by decide)).symm.trans l

/-- Six spatial sites of separation convert into twelve more
ticks on the same detector. -/
theorem Path.sameSite (h : Path x 0 (band b)) : run x 12 0=b := h.twice.read

structure Header (x : Row) (n : Nat) (b : Bool) : Prop where
  ready : Base x (endSite n)
  packet : Slot x (endSite n) 8 (sent b)

theorem Header.fires (h : Header x n b) : result x (endSite n)=true := by
  have k : ∀p,(sent p).all (fun v => gate (v.testBit 0) (v.testBit 1) (v.testBit 2))=true :=
    by decide +kernel
  obtain ⟨v,e,m⟩ := h.packet
  have a : v.testBit 0=x (endSite n) := by simpa using m 0 (by decide)
  have g : v.testBit 1=x (endSite n+1) := m 1 (by decide)
  have j : v.testBit 2=x (endSite n+2) := m 2 (by decide)
  rw [result,←a,←g,←j]
  exact List.all_eq_true.mp (k b) v e

theorem Header.first (h : Header x n b) (l : 0<n) : First x (30*n+5) := by
  have g := h.ready.decision l
  exact ⟨g.2.mpr h.fires,g.1⟩

theorem Header.send (h : Header x n b) : Path (run x 5) (15*↑n) (start b) := by
  have a := h.ready.exposed.on (h.ready.output.trans h.fires)
  rw [←run_add] at a
  have f : Has x (endSite n-7) 7 0x47 := by
    intro i l
    rw [h.ready _ (by omega),show endSite n-7+↑i-endSite n+2=(i:Int)-5 by omega]
    exact (show ∀j : Fin 7,(0x47:Nat).testBit j.val=stock (↑j.val-5)
      by decide +kernel) ⟨i,l⟩
  refine ⟨a,?_⟩
  rw [show (15:Int)*↑n=endSite n-↑(7:Nat)+↑(5:Nat) by unfold endSite;omega]
  exact h.packet.pass f (by decide) (enter b)

theorem Header.answer (h : Header x n b) (l : 0<n) (e : 2∣n) :
    run x (30*n+5+12) 0=b := by
  have k := h.send.settle.retain ((5*n)/2-2)
  rw [←run_add,←run_add,show 5+(24+12*(5*n/2-2))=30*n+5 by omega,
      show (15:Int)*↑n-12-6*↑(5*n/2-2)=0 by omega] at k
  rw [run_add]
  exact k.sameSite

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
