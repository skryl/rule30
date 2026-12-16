import Rule30.DoubleRelayBobbinTrackLatchJitterTapePhysical

/-! Calibrate an unknown time origin from one successful noisy pair.
Afterwards each individual reading can stand alone. Its exponent can
vary freely, including a fresh epoch or a differently padded board. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Calibration
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Missing (valuation)
open Physical (tick rank)
open TrackClock (strobes)
set_option Elab.async false

def estimate (d x y : Nat) (u : Word) :=
  let z := measure (pack d x) y
  x-Single.signal u (valuation z-shift true z)

def establish (d x y : Nat) :=
  (Pair.inspect true (measure (pack d x) y)).map fun z => estimate d x y z.1

def capture (d a t : Nat) := Single.unpack (measure (pack d a) t)

variable {p : CTS.Program} {w u v : Word} {n k t x y a b d e : Nat}

theorem independent (h : 3≤v.length) (l : d+2≤n)
    (origin : Close d a b) (seen : Close d (a+Single.signal v n) x) :
    capture d b x=some v := by
  have t : 2^(d+3)∣a+Single.signal v n-a := by
    rw [Nat.add_sub_cancel_left,Single.signal]
    apply Nat.dvd_trans (Nat.pow_dvd_pow 2 (show d+3≤n+1 by omega))
    rw [Nat.pow_succ]
    refine Nat.mul_dvd_mul (Nat.dvd_refl _) ?_
    have := Queue.twice v
    exact ⟨Queue.body v/2+2,by omega⟩
  rw [capture,round origin seen (Nat.le_add_right _ _) t,Nat.add_sub_cancel_left,Single.exact n h]

private theorem exponent (live : ∀j,line p w j≠[]) (wide : 5≤(line p w k).length)
    (l : k<t) (e : Nat) :
    let z := 2^e*(strobes p w t-strobes p w k)
    valuation z-shift true z=e+Missing.rank p+3*k := by
  let r : Nat → Nat := fun i => if i=0 then k else t+(i-1)
  have inc : ∀i,r i<r (i+1) := by
    intro i
    unfold r
    split <;> split <;> omega
  obtain ⟨m,z⟩ := Read.signal live inc 0 e (Nat.le_refl 0)
  have g := Strobe.Cache.compare p w inc 0 e (Nat.le_refl 0)
  rw [z,Nat.add_sub_cancel_left] at g
  change _=2^e*(strobes p w t-strobes p w k) at g
  dsimp only
  rw [shift,if_pos rfl,(identifies live wide l e).1,←g,Missing.odd _ _ (by omega)]
  exact Nat.add_sub_cancel (e+Missing.rank p+3*k) (if (line p w k).headD false then 1 else 3)

theorem anchored (live : ∀j,line p w j≠[]) (wide : 5≤(line p w k).length)
    (l : k<t) (res : d+2≤rank p w e k)
    (f : Close d (tick p w a e k) x) (g : Close d (tick p w a e t) y) :
    Close d (a+2^e) (estimate d x y (line p w k)) := by
  simp only [estimate,Physical.rounded live l res f g,exponent live wide l]
  rw [Physical.aligned live] at f
  unfold Close rank at *
  have := Nat.two_pow_pos e
  omega

theorem safe (live : ∀j,line p w j≠[]) (wide : 5≤(line p w k).length)
    (l : k<t) (res : d+2≤rank p w e k)
    (f : Close d (tick p w a e k) x) (g : Close d (tick p w a e t) y)
    (ok : establish d x y=some b) :
    Close d (a+2^e) b := by
  rw [establish,Physical.pair live wide l res f g] at ok
  split at ok
  · change some (estimate d x y (line p w k))=some b at ok
    rw [←Option.some.inj ok]
    exact anchored live wide l res f g
  contradiction

theorem available (live : ∀j,line p w j≠[]) (wide : 5≤(line p w k).length)
    (l : k+(line p w k).length+2≤t) (res : d+2≤rank p w e k)
    (f : Close d (tick p w a e k) x) (g : Close d (tick p w a e t) y) :
    ∃b,establish d x y=some b ∧ Close d (a+2^e) b := by
  have z : k<t := by omega
  refine ⟨_,?_,anchored live wide z res f g⟩
  rw [establish,Physical.pair live wide z res f g,if_pos (by left;omega)]
  rfl

theorem single (live : ∀j,line p w j≠[]) (wide : 3≤(line p w k).length)
    (res : d+2≤rank p w e k) (origin : Close d (a+2^e) b)
    (f : Close d (tick p w a e k) x) :
    capture d b x=some (line p w k) := by
  rw [Physical.aligned live] at f
  exact independent wide res origin f

private theorem self (d x : Nat) : Close d x x := ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem literal {m : Nat} (q : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) (k : Nat)
    (f : Close 282 (TrackOrigin.literalClock q s k) x) :
    capture 282 1 x=some (line Script.program (Script.tape q s) k) := by
  have h : 284≤Missing.rank Script.program := minimum Script.P
  apply single (a:=0) (e:=0) (TrackOrigin.live q s)
    (Nat.le_trans (by decide : 3≤5) (Strobe.width (Script.correct q s) k))
    (by unfold rank;omega) (self _ _)
  simpa only [tick,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using f

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Calibration
