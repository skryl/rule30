import Rule30.MovingReelSieve

/-!
Reconstruct the time columns on the west from the two short
boundary traces and the requested western continuation.
-/
namespace Rule30.MovingReel.Sieve
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Gauge (Shield)

def site (i : Nat) : Int := 5-↑i

def prev (s : Slot) (c : Bool) (a b : Nat) :=
  (a ||| b) ^^^ (((a >>> 1) % 2^(ticks s-1)) ||| (if c then 2^(ticks s-1) else 0))

def pair (s : Slot) (y : Row) : Nat → Nat × Nat
  | 0 => (west s,east s)
  | i+1 =>
    let p := pair s y i
    (prev s (y (site i)) p.1 p.2,p.1)

def cell (s : Slot) (y : Row) (i t : Nat) :=
  if t<ticks s then (pair s y i).1.testBit t else y (site i)

def push (s : Slot) (y : Row) : Row := fun j=>
  if j<6 then cell s y (5-j).toNat 0 else Gauge.base j

def Ready (z y : Row) := Low z y ∧ Shield z

structure Along (z : Row) (s : Slot) (y : Row) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell s y i t
  guard : Guard z s t

variable {s : Slot} {i t : Nat} {z y : Row}

theorem pos (s : Slot) : 0<ticks s := by cases s <;> simp [ticks]

theorem cap (c : Bool) (m t : Nat) :
    (if c then 2^m else 0 : Nat).testBit t=(c && decide (m=t)) := by
  cases c
  · simp
  exact Nat.testBit_two_pow

theorem past (i : Nat) (h : t<ticks s) :
    cell s y (i+1) t=((cell s y i t || (pair s y i).2.testBit t) ^^ cell s y i (t+1)) := by
  have f : (((pair s y i).1 >>> 1) % 2^(ticks s-1) |||
        (if y (site i) then 2^(ticks s-1) else 0)).testBit t=cell s y i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,cap,cell,Nat.add_comm 1]
    by_cases l : t+1<ticks s
    · rw [if_pos l,decide_eq_true (by omega : t<ticks s-1),
        decide_eq_false (by omega : ¬ticks s-1=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<ticks s-1),
      decide_eq_true (by omega : ticks s-1=t)];simp
  rw [cell,if_pos h,pair]
  dsimp only
  rw [prev,Nat.testBit_xor,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem Along.next (p : Along z s y t) (h : t<ticks s) : Along (step z) s y (t+1) := by
  have m := p.guard.next h (by
    rw [←show site 0=5 by decide,p.left,cell,if_pos h,pair])
  refine ⟨?_,m.2⟩
  intro i
  have g : (cell s y i t || z (site i+1))=
      (cell s y i t || (pair s y i).2.testBit t) := by
    cases i with
    | zero =>
      rw [cell,if_pos h,pair,show site 0+1=6 by decide]
      rcases m.1 with f|f
      · dsimp only;rw [f,Bool.true_or,Bool.true_or]
      rw [f]
    | succ i =>
      rw [show site (i+1)+1=site i by unfold site;omega,p.left,pair]
      dsimp only
      rw [cell,cell,if_pos h,if_pos h,pair]
  rw [step,show site i-1=site (i+1) by unfold site;omega,p.left,p.left,
    localRule,g,past i h]
  exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _

theorem Ready.along (f : Ready z (push s y)) (l : t≤ticks s) : Along (run z t) s y t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,initial s f.2⟩
    rw [run,f.1 _ (by unfold site;omega),push,if_pos (by unfold site;omega),
      show (5-site i).toNat=i by unfold site;omega]
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem Ready.next (f : Ready z (push s y)) : Ready (run z (ticks s)) y := by
  have m := f.along (Nat.le_refl _)
  refine ⟨?_,m.guard.last⟩
  intro j l
  have g := m.left (5-j).toNat
  rw [cell,if_neg (by omega),show site (5-j).toNat=j by unfold site;omega] at g
  exact g

end Rule30.MovingReel.Sieve
