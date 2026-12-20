import Rule30.TrackSpoolQuotientDelayPaceTripleCold

/-!
The first write translates a live bit into a 68-tick shift. At the
new departure the five western sites carry the current low three
quotient digits. The joint 21-site output is unchanged by replacing
a generated one by zero and using the early departure.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half.Band (Idle Pair Flight Valid flight)
open Charge (room word)
open Ruler (frame)
set_option maxHeartbeats 4000000

def Ready (x : Row) (j : Int) (q : Nat) (b : Bool) :=
  Strip x j 264 plate ∧ Strip x (j+264) (room b) (word b) ∧
  Strip x (j-5) 5 (rail (1088*(q%8)))

def Out (x : Row) (j : Int) (q : Nat) (b : Bool) :=
  Flight edge x j (wait b) 16 (packet b) ∧
    Strip x (j-5) 5 (rail (1088*(q%8)))

def window (b d e f : Bool) := 32*packet b+slot b d e f

variable {x : Row} {j : Int} {A q n k r : Nat} {b d e f : Bool}

theorem launch (s : Strip x j 264 plate) (p : Strip x (j+264) n k)
    (h : Valid edge 0 (wait b) (264+n) (2^264*k+plate) 16 (packet b) r=true) :
    Flight edge x j (wait b) 16 (packet b) := by
  have u : Strip x j (264+n) (2^264*k+plate) := by
    have f : Strip x (j+264-↑(264:Nat)) 264 plate := by
      rw [show j+264-↑(264:Nat)=j by omega]
      exact s
    have e := HiddenTile.Pace.join f p base.2.1
    rwa [show j+264-↑(264:Nat)=j by omega] at e
  have l : Idle edge x j 0 := by intro i d;omega
  have a : Strip (frame x 0) j (264+n) (2^264*k+plate) := by rwa [Ruler.origin]
  have d := flight l a h (fun _ => rfl)
  rwa [Nat.zero_add] at d

theorem Ready.go (h : Ready x j q b) : Out x j q b := by
  refine ⟨?_,h.2.2⟩
  cases b
  · exact launch h.1 h.2.1 zero
  exact launch h.1 h.2.1 one

theorem Ready.live (h : Ready x j q b) : x (j+272)=b := by
  have e := h.2.1 8 (by cases b <;> decide)
  rw [show j+264+↑(8:Nat)=j+272 by omega] at e
  exact e.trans (by cases b <;> decide)

theorem Ready.erase (h : Ready x j q true) : Out (put x (j+272) false) j q false := by
  have u : Strip (put x (j+272) false) j 264 plate := by
    intro i l
    rw [put,if_neg (by omega)]
    exact h.1 i l
  have p := HiddenTile.Cascade.edit h.2.1 8 false
  rw [show j+264+↑(8:Nat)=j+272 by omega] at p
  refine ⟨launch u p clear,?_⟩
  intro i l
  rw [put,if_neg (by omega)]
  exact h.2.2 i l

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
  have s : eff (packet b)=eff v.val :=
    (by decide : ∀B : Bool,∀p : Fin 4,
      (packet B).testBit 0=p.val.testBit 0 →
      (packet B).testBit 1=p.val.testBit 1 → eff (packet B)=eff p.val) b v m n
  exact (base.2.2 b false false false).2.2 (s.trans r)

theorem Out.joint (h : Out x j q b)
    (l : q%8=4*f.toNat+2*e.toNat+d.toNat) :
    Strip (frame x (wait b)) (j-5) 21 (window b d e f) := by
  let c := 1088*(q%8)
  have y (i : Nat) :
      rail (c+i)<32 ∧ eff (rail (c+i))=eff (rail (c+i)) ∧
      ∀p : Fin 4,eff p.val=edge i →
        HiddenTile.tick (2^5*p.val+rail (c+i))%2^5=rail (c+(i+1)) := by
    have r := track ⟨(c+i)%8704,by omega⟩
    have a : ∀t,rail t=rail (t%8704) := by intro t;rw [rail,rail,Nat.mod_mod]
    have t : edge ((c+i)%8704)=edge i := by
      rw [edge,edge,show (c+i)%8704%1088=i%1088 by unfold c;omega]
    dsimp only at r
    rw [←a,t,a ((c+i)%8704+1),
      show ((c+i)%8704+1)%8704=(c+(i+1))%8704 by omega,←a] at r
    exact ⟨r.1,rfl,r.2⟩
  have z := (LampStop.Octave.Half.Band.idle (vAt:=fun i => rail (c+i))
    (c:=fun i => eff (rail (c+i))) (by decide) y h.2 h.1.1).1
  unfold c at z
  rw [l,(base.2.2 b d e f).1] at z
  exact HiddenTile.Pace.join z h.1.2 (base.2.2 b d e f).2.1

theorem Out.extend (h : Out (frame x (atTime A q)) j q b)
    (u : Idle (drive A) x j (atTime A q)) :
    Idle (drive A) x j (atTime A q+wait b) ∧
    ¬Pair (drive A) (frame x (atTime A q+wait b)) j (atTime A q+wait b) := by
  rw [Ruler.add]
  constructor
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

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
