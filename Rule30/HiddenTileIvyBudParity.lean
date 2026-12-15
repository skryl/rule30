import Rule30.HiddenTileIvyBudClock

/-! The parity of one complete period is independent of the
phase at which reading starts. Three changed samples suffice
to exclude every cyclic rotation of the empty word. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)
open Fir (view)

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => parity f k ^^ f k

def count (r : Nat → Row) (n t : Nat) := parity (fun k => r (t+k) 0) (length n)
def seed (n : Nat) (i : Slot) := view (Twig.fill (supply n) i) probe
def signal (n t : Nat) := run (seed n 0) t 0
def alarm (r : Nat → Row) (n t : Nat) := ∀u,u<length n → r (t+u) 0=signal n u
def matchParity (r : Nat → Row) (n t : Nat) := count r n t=count (run (seed n 0)) n 0

variable {f h : Nat → Bool} {r : Nat → Row} {x : Row} {n u t : Nat} {i : Slot}

theorem seed.ready (n : Nat) (i : Slot) : Ready (seed n i) n i := by
  have a : machine (seed n i)=Twig.fill (supply n) i := by
    funext j
    rw [machine,seed,view,view,probe,show (-16856:Int)+(16856+j)=j by omega]
  rw [Ready,a]
  exact (initial _ _).start

theorem parity.equal (e : ∀j,j<u → f j=h j) : parity f u=parity h u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [parity,parity,ih (fun j l => e _ (by omega)),e _ (by omega)]

theorem parity.start (f : Nat → Bool) (u : Nat) :
    parity f (u+1)=(f 0 ^^ parity (fun j => f (j+1)) u) := by
  induction u with
  | zero => simp [parity]
  | succ u ih =>
    rw [parity,ih,parity,Bool.xor_assoc]

theorem count.slide (r : Nat → Row) (n t : Nat) :
    count r n (t+1)=((count r n t ^^ r t 0) ^^ r (t+length n) 0) := by
  have h := parity.start (fun j => r (t+j) 0) (length n)
  rw [parity] at h
  have e : ∀a b c d : Bool,((a ^^ b)=(c ^^ d)) → d=((a ^^ c) ^^ b) := by decide
  rw [count,count]
  simp only [show ∀j,t+1+j=t+(j+1) from fun _ => by omega]
  exact e _ _ _ _ h

theorem count.periodic (e : Cyclic r 0 (length n)) (t : Nat) : count r n t=count r n 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [slide,e _ (by omega),ih];simp

theorem alarm.parity (a : alarm r n t) : matchParity r n t := by
  apply parity.equal
  intro j e
  rw [Nat.zero_add]
  exact a j e

def odd (t : Nat) := (24483<t ∧ t≤24517) ∨ 24616<t

theorem parity.breakpoints (q : ∀t,t<u → (f t≠h t ↔ sensitive t)) :
    parity f u≠parity h u ↔ odd u := by
  induction u with
  | zero => exact iff_of_false (by simp [parity]) (by unfold odd;omega)
  | succ u ih =>
    have e : ∀a b c d : Bool,((a ^^ b)≠(c ^^ d)) ↔
        (a≠c ∧ ¬b≠d) ∨ (¬a≠c ∧ b≠d) := by decide
    rw [parity,parity,e,ih (fun t h => q _ (by omega)),q _ (by omega)]
    unfold odd sensitive
    omega

end Rule30.HiddenTile.Ivy.Bud
