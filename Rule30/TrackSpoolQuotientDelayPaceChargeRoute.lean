import Rule30.TrackSpoolQuotientDelayPaceChargeCold

/-!
The two arrivals at the divider have identical timing. The cell at
offset 8 carries the generated bit. The downstream plate writes that
bit into a new delay, with a common eight-cell leading packet.
Clearing that one cell on the late path gives the early path.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Idle Pair Flight Valid flight)
open Ruler (frame)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1600

def Ready (x : Row) (j : Int) (q : Nat) (b : Bool) :=
  Strip x j 548 plate ∧ Strip x (j+548) (room b) (word b) ∧
  x (j-1)=rail (1088*(q%2))

def Out (x : Row) (j : Int) (q : Nat) (b : Bool) :=
  Flight edge x j (wait b) 8 62 ∧ x (j-1)=rail (1088*(q%2))

variable {x y : Row} {j : Int} {A q t n k r : Nat} {b : Bool}

theorem launch (s : Strip x j 548 plate) (p : Strip x (j+548) n k)
    (h : Valid edge 0 (wait b) (548+n) (2^548*k+plate) 8 62 r=true) :
    Flight edge x j (wait b) 8 62 := by
  have u : Strip x j (548+n) (2^548*k+plate) := by
    have f : Strip x (j+548-↑(548:Nat)) 548 plate := by
      rw [show j+548-↑(548:Nat)=j by omega]
      exact s
    have e := HiddenTile.Pace.join f p base.2.1
    rwa [show j+548-↑(548:Nat)=j by omega] at e
  have l : Idle edge x j 0 := by intro i d;omega
  have a : Strip (frame x 0) j (548+n) (2^548*k+plate) := by rwa [Ruler.origin]
  have d := flight l a h (fun _ => rfl)
  rwa [Nat.zero_add] at d

theorem Ready.go (h : Ready x j q b) : Out x j q b := by
  refine ⟨?_,h.2.2⟩
  cases b
  · exact launch h.1 h.2.1 zero
  exact launch h.1 h.2.1 one

theorem Ready.live (h : Ready x j q b) : x (j+556)=b := by
  have e := h.2.1 8 (by cases b <;> decide)
  rw [show j+548+↑(8:Nat)=j+556 by omega] at e
  exact e.trans (by cases b <;> decide)

theorem Ready.erase (h : Ready x j q true) : Out (put x (j+556) false) j q false := by
  have u : Strip (put x (j+556) false) j 548 plate := by
    intro i l
    rw [put,if_neg (by omega)]
    exact h.1 i l
  have p := HiddenTile.Cascade.edit h.2.1 8 false
  rw [show j+548+↑(8:Nat)=j+556 by omega] at p
  refine ⟨launch u p clear,?_⟩
  rw [put,if_neg (by omega),h.2.2]

theorem Out.first (h : Out x j q b) :
    ¬Pair edge (frame x (wait b)) j (wait b) := by
  intro d
  have a := h.1.2 0 (by decide)
  have u := h.1.2 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a u
  obtain ⟨v,z,r⟩ := d.small
  have m := z 0 (by decide)
  have n := z 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at m n
  rw [a] at m
  rw [u] at n
  rw [(base.2.2 b false).2.1] at r
  exact (by decide : ∀p : Fin 4,(62:Nat).testBit 0=p.val.testBit 0 →
    (62:Nat).testBit 1=p.val.testBit 1 → eff p.val≠3) v m n r

theorem Out.extend (h : Out (frame x (atTime A q)) j q b)
    (u : Idle (drive A) x j (atTime A q)) :
    Flight (drive A) x j (atTime A q+wait b) 8 62 ∧
    ¬Pair (drive A) (frame x (atTime A q+wait b)) j (atTime A q+wait b) := by
  rw [Flight,Ruler.add]
  refine ⟨⟨?_,h.1.2⟩,?_⟩
  · intro i l
    by_cases g : i<atTime A q
    · exact u _ g
    obtain ⟨m,d,r⟩ := h.1.1 (i-atTime A q) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at d
    exact ⟨m,d,r.trans (by
      conv => rhs;arg 2;rw [←Nat.add_sub_of_le (show atTime A q≤i by omega)]
      rw [aligned])⟩
  · rintro ⟨m,d,r⟩
    rw [aligned] at r
    exact h.first ⟨m,d,r⟩

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
