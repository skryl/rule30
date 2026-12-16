import Rule30.MovingReelNineGate

/-!
Reconstruct the time columns on the west from the two short
boundary traces and the requested western continuation.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Sieve (site cap Ready)
open Horn (Live)

def prev (c : Bool) (a b : Nat) :=
  (a ||| b) ^^^ (((a >>> 1) % 2^65) ||| (if c then 2^65 else 0))

def pair (y : Row) : Nat → Nat × Nat
  | 0 => (west,east)
  | i+1 =>
    let p := pair y i
    (prev (y (site i)) p.1 p.2,p.1)

def cell (y : Row) (i t : Nat) :=
  if t<66 then (pair y i).1.testBit t else y (site i)

def send (y : Row) : Row := fun j=>
  if j<6 then cell y (5-j).toNat 0 else Gauge.base j

structure Along (z : Row) (y : Row) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell y i t
  guard : Guard z t

variable {i t : Nat} {z y : Row}

theorem past (i : Nat) (h : t<66) :
    cell y (i+1) t=((cell y i t || (pair y i).2.testBit t) ^^ cell y i (t+1)) := by
  have f : (((pair y i).1 >>> 1) % 2^65 |||
        (if y (site i) then 2^65 else 0)).testBit t=cell y i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,cap,cell,Nat.add_comm 1]
    by_cases l : t+1<66
    · rw [if_pos l,decide_eq_true (by omega : t<65),
        decide_eq_false (by omega : ¬65=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<65),
      decide_eq_true (by omega : 65=t)];simp
  rw [cell,if_pos h,pair]
  dsimp only
  rw [prev,Nat.testBit_xor,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem Along.next (p : Along z y t) (h : t<66) : Along (step z) y (t+1) := by
  have m := p.guard.next h (by
    rw [←show site 0=5 by decide,p.left,cell,if_pos h,pair])
  refine ⟨?_,m.2⟩
  intro i
  have g : (cell y i t || z (site i+1))=
      (cell y i t || (pair y i).2.testBit t) := by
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

theorem along (f : Live z (send y)) (l : t≤66) : Along (run z t) y t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,?_⟩
    · rw [run,f.low _ (by unfold site;omega),send,if_pos (by unfold site;omega),
        show (5-site i).toNat=i by unfold site;omega]
    rw [run]
    apply beginGuard
    rcases f with h|h
    · left
      rw [h]
      exact fun _ l=>by rw [send,if_neg (by omega)]
    exact .inr h.2
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem sent (f : Live z (send y)) : Ready (run z 66) y := by
  have m := along f (Nat.le_refl _)
  refine ⟨?_,m.guard.finish⟩
  intro j l
  have g := m.left (5-j).toNat
  rw [cell,if_neg (by omega),show site (5-j).toNat=j by unfold site;omega] at g
  exact g

end Rule30.MovingReel.Nine
