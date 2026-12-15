import Rule30.CompassQueueFlareCutPin

/-! A successful wave with its control bit inverted enters the
stationary shield. The proof permits all 32 extensions of the
ten-bit wave profile that affect the shield before it locks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Bell.Crest.Scan.Relay (Contact)
open Packet (Has evolve)
open Center.Reverse (word)

def delay (b : Bool) := if b then 1 else 7
def total (b : Bool) := lag b+delay b
def phaseAt (b : Bool) := total b-3
def Locked (x : Row) (r : Nat) :=
  Band x 6 (18+39*↑r) 9 (shield r)

variable {x : Row} {b : Bool} {r : Nat}

set_option maxHeartbeats 2000000 in
private theorem transitions : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +kernel

theorem Locked.keep (h : Locked x r) (l : r<11) (t : Nat) :
    Locked (run x t) ((r+t)%11) := by
    induction t with
    | zero => simpa [run,Nat.mod_eq_of_lt l] using h
    | succ t ih =>
      have g := Band.next ih (fixed (by decide) (transitions ⟨(r+t)%11,by omega⟩))
      dsimp only at g
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show ((r+t)%11+1)%11=(r+(t+1))%11 by omega] at g
      apply g.phase
      omega

theorem Locked.silent (h : Locked x r) (l : r<11) : ¬rings x := by
  rintro ⟨t,g⟩
  exact (h.keep l t).1.quiet (by decide) (by omega) g

theorem sizes (b : Bool) : 5≤total b ∧ total b≤9 := by cases b <;> decide

theorem contact (h : PulseAt x 9 b) : Contact x false := by
  refine ⟨h.1,?_⟩
  rw [←Port.shrink _ _ 10 _ (by decide),h.2]
  cases b <;> decide

private def finalBits (b : Bool) (u : Nat) :=
  evolve (switched b (profile b+1024*u)) (delay b)

set_option maxHeartbeats 2000000 in
private theorem inside : ∀ b : Bool,∀ u : Fin 32,
    (shield (phaseAt b)).testBit ((finalBits b u.val >>> (26-total b))%512)=true ∧
    ∀ i : Fin 6,(finalBits b u.val).testBit (20-total b+i.val)=
      bit (38+↑i.val+39*↑(total b)) := by
  decide +kernel

theorem lock (h : PulseAt x 9 b) : Locked (run (cut x b) (delay b)) (phaseAt b) := by
  have g := sizes b
  have v : word x 9 15%1024=profile b := (Port.shrink x 9 15 10 (by decide)).trans h.2
  have z : word x 9 15<32768 := Center.Reverse.short ..
  let u : Fin 32 := ⟨word x 9 15/1024,by omega⟩
  have w : Has (run (cut x b) (delay b)) (-20+↑(total b)) (44-2*total b)
      (finalBits b u.val) := by
    have k := (flipBit h.1 b 15).after (delay b) (m:=44-2*total b)
      (by unfold total at *;omega)
    rw [show -20+↑(lag b)+↑(delay b)= -20+↑(total b) by unfold total;omega,
      show word x 9 15=profile b+1024*u.val by unfold u;dsimp;omega] at k
    exact k
  have y := inside b u
  constructor
  · intro i l
    by_cases t : i<0
    · have a := baseRun (west (contact h) b) (delay b)
      rw [a i (by unfold pin;unfold total at g;omega)]
      unfold pin phaseAt total
      unfold total at g
      exact same (by omega)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j := ⟨i.toNat,by omega⟩
    have a := y.2 ⟨j,by omega⟩
    dsimp only at a
    rw [w _ (by omega),show -20+↑(total b)+↑(20-total b+j)=↑j by omega] at a
    rw [a]
    unfold phaseAt
    exact same (by omega)
  rw [chip w (r:=26-total b) (by omega) (by omega)]
  exact y.1

theorem silenced (h : PulseAt x 9 b) : ¬rings (cut x b) := by
  have g := sizes b
  rintro ⟨t,v⟩
  by_cases e : t<delay b
  · have w := baseRun (west (contact h) b) t
    exact w.quiet (by unfold pin;unfold total at g;omega) (by unfold pin;omega) v
  apply (lock h).silent (by unfold phaseAt;omega)
  exact ⟨t-delay b,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
