import Rule30.MovingReelReed

/-!
Reconstruct the time columns on the west from the two short
boundary traces and the requested western continuation.
-/
namespace Rule30.MovingReel.Reed
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (Low)
open Sieve (site cap Ready)
open Nine (prev)

def pair (p : Slot) (y : Row) : Nat → Nat × Nat
  | 0 => (west p,east)
  | i+1 =>
    let p := pair p y i
    (prev (y (site i)) p.1 p.2,p.1)

def cell (p : Slot) (y : Row) (i t : Nat) :=
  if t<66 then (pair p y i).1.testBit t else y (site i)

def send (p : Slot) (y : Row) : Row := fun j=>
  if j<6 then cell p y (5-j).toNat 0 else Gauge.base j

structure Along (z : Row) (p : Slot) (y : Row) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell p y i t
  guard : Guard z p t

variable {i t : Nat} {z y : Row} {p : Slot}

theorem past (i : Nat) (h : t<66) :
    cell p y (i+1) t=((cell p y i t || (pair p y i).2.testBit t) ^^ cell p y i (t+1)) := by
  have f : (((pair p y i).1 >>> 1) % 2^65 |||
        (if y (site i) then 2^65 else 0)).testBit t=cell p y i (t+1) := by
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

theorem Along.next (a : Along z p y t) (h : t<66) : Along (step z) p y (t+1) := by
  have m := a.guard.next h (by
    rw [←show site 0=5 by decide,a.left,cell,if_pos h,pair])
  refine ⟨?_,m.2.2⟩
  intro i
  have g : (cell p y i t || z (site i+1))=
      (cell p y i t || (pair p y i).2.testBit t) := by
    cases i with
    | zero =>
      rw [cell,if_pos h,pair,show site 0+1=6 by decide]
      rcases m.1 with f|f
      · dsimp only;rw [f,Bool.true_or,Bool.true_or]
      rw [f]
    | succ i =>
      rw [show site (i+1)+1=site i by unfold site;omega,a.left,pair]
      dsimp only
      rw [cell,cell,if_pos h,if_pos h,pair]
  rw [step,show site i-1=site (i+1) by unfold site;omega,a.left,a.left,
    localRule,g,past i h]
  exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _

theorem along (f : Ready z (send p y)) (l : t≤66) : Along (run z t) p y t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,?_⟩
    · rw [run,f.1 _ (by unfold site;omega),send,if_pos (by unfold site;omega),
        show (5-site i).toNat=i by unfold site;omega]
    exact initial f.2 _
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem trace (f : Ready z (send p y)) (l : t<66) :
    run z t 5=(west p).testBit t := by
  rw [←show site 0=5 by decide,(along f (Nat.le_of_lt l)).left,cell,if_pos l,pair]

theorem gate (f : Ready z (send p y)) :
    run z 32 5=p.1 ∧ run z 36 5=p.2 ∧ run z 41 6=result p := by
  rw [trace f (by decide),trace f (by decide)]
  refine ⟨?_,?_,((along f (t:=41) (by decide)).guard.next (by decide)
    (trace f (by decide))).2.1 rfl⟩
  all_goals rcases p with ⟨b,c⟩;cases b <;> cases c <;> rfl

theorem sent (f : Ready z (send p y)) : Ready (run z 66) y := by
  have m := along f (Nat.le_refl _)
  refine ⟨?_,m.guard.finish⟩
  intro j l
  have g := m.left (5-j).toNat
  rw [cell,if_neg (by omega),show site (5-j).toNat=j by unfold site;omega] at g
  exact g

end Rule30.MovingReel.Reed
