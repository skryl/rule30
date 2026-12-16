import Rule30.DoubleRelayBobbinTrackQuietBeam

/-! Every sufficiently late moving contact physically emits its high
as a string of 0110 packets at exact two-tick spacing. All packets
in a string use the same orientation. The duration grows with rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

namespace Beam

def Packet (x : Row) (t : Nat) (a : Int) (vertical : Bool) :=
  Bend x t a ∧ if vertical then Down x t a else Across x t a

def Train (x : Row) (t : Nat) (a : Int) (n : Nat) :=
  ∃j : Nat,j≤1 ∧ ∃v,∀i : Nat,i≤n → Packet x (t+(j+2*i)) (a+↑(j+2*i)) v

variable {x : Row} {t r : Nat} {a : Int} {b : Bool} {v : Bool}

theorem packet_after (h : Beam x t a b r) (hr : 10≤r) (e : Packet x t a v) :
    Packet x (t+2) (a+2) v := by
  have z := (h.repeat_two hr).mpr e.1
  have g := h.form (by omega) e.1
  have p := e.2
  obtain ⟨rfl,_⟩ := (h.bend (by omega)).mp e.1
  have d := h.next (by omega)
  have q := d.next (by omega)
  rw [show a+2=a+1+1 by omega] at z ⊢
  have f := q.form (by omega) z
  rw [d.toggle.2,h.toggle.2,Bool.not_not] at f
  refine ⟨z,?_⟩
  cases v
  · exact f.1.mpr (g.1.mp p)
  exact f.2.mpr (g.2.mp p)

theorem copies (h : Beam x t a b r) (e : Packet x t a v) (i : Nat) (hi : 4*i+6≤r) :
    Packet x (t+2*i) (a+↑(2*i)) v := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have g := (h.drift (2*i) (by omega)).packet_after (by omega) (ih (by omega))
    rw [Nat.mul_succ,←Nat.add_assoc,Int.natCast_add,←Int.add_assoc]
    exact g

theorem train (h : Beam x t a b r) (n : Nat) (hr : 4*n+8≤r) :
    Train x t a n ↔ b=true := by
  constructor
  · rintro ⟨j,l,v,g⟩
    have e := (g 0 (Nat.zero_le n)).1
    rw [Nat.mul_zero,Nat.add_zero] at e
    exact (((h.drift j (by omega)).bend (by omega)).mp e).1
  intro z
  obtain ⟨j,l,p,g⟩ := (h.packet (by omega)).mpr z
  have u : ∃v,Packet x (t+j) (a+↑j) v := by
    rcases g with g|g
    · exact ⟨false,p,g⟩
    exact ⟨true,p,g⟩
  obtain ⟨v,f⟩ := u
  refine ⟨j,l,v,fun i hi => ?_⟩
  rw [←Nat.add_assoc,Int.natCast_add,←Int.add_assoc]
  exact (h.drift j (by omega)).copies f i (by omega)

theorem causal (h : Beam x t a b r) (n : Nat) (hr : 4*n+8≤r) :
    Train (veto x t a) 0 a n ↔ ¬Train x t a n := by
  rw [h.train n hr,h.edited.train n hr]
  simp

end Beam

theorem margin (k : Nat) : clock.tap (k+1)≤ -4-↑k := by
  induction k with
  | zero => decide +kernel
  | succ k ih => have := clock.decrease (k+1);omega

def position (k t : Nat) := clock.tap (k+1)+(t : Int)

theorem corridor {w : Word} {t k : Nat} (h : 2^(k+1) ∣ age 0 w+t) :
    Beam (board w) t (position k t) (ray (board w) k t) (k+2) := by
  refine ⟨rfl,?_⟩
  obtain ⟨r,e⟩ := h
  intro i l u
  unfold position at l u
  have d := clock.periodic 0 (k+1) r (i-↑t) (by omega)
  rw [Nat.zero_add,←e,clock.zero,clock.add,show clock.P=1 from rfl,Nat.one_mul,
    Ruler.frame,Int.sub_add_cancel] at d
  rw [board,d]
  have := margin k
  change TrackBeacon.pair (i-↑t)=false
  exact decide_eq_false (by omega)

theorem opening (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    2^(k+1) ∣ age 0 w + tick p w.length (board w) loss k := by
  rw [tick,restored,late,date,←Nat.add_assoc,←Nat.add_assoc,(aligned p w k).1]
  apply Nat.dvd_add
  · refine ⟨2+number (line p w k),?_⟩
    rw [age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1
    omega
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _

theorem beam (p : CTS.Program) (w : Word) (loss : Nat → Nat) (k : Nat) :
    let x := board w
    let t := tick p w.length x loss k
    Beam x t (position k t) (signal p w.length x loss k) (k+2) :=
  corridor (opening p w loss k)

end Rule30.DoubleRelay.Bobbin.Track.Quiet
