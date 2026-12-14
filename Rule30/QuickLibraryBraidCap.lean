import Rule30.QuickLibraryBraidInterior
import Rule30.QuickLibraryBraidReplay

/-!
A finite stop after n crossings. The prepared left part depends
only on n. The same two timing rays work for every address and every
data record. The right end is blank, so every sparse replay of the
finite program still takes place.
-/
namespace Rule30.Quick.Seven.Library.Braid.Cap
open Packet
open Pulse (Left pull)
open Watched.Control (Rail Pair)
open Carrier (Stable alt flash)

def terminal (i : Nat) :=
  if i≤360 then true else if i≤362 then false
  else if i=363 then true else decide (i%2=0)

def rays (i : Nat) : Pair := ((edge i).testBit 0,(edge i).testBit 1)

def wind (t : Nat) : Nat → Rail
  | 0 => terminal
  | i+1 => pull (wind t i) (rays (t-1-i))

def start (n : Nat) : Int := 82*↑n-10

def low (n : Nat) : Int := 1-↑(time n)

def length (n : Nat) := 364+5*time n

def seed (a : Bool) (s : Tape) (n : Nat) : Row := fun i =>
  if i<low n then wind (time n) (time n) (low n-1-i).toNat
  else row a s (i-start n)

theorem bottom (n : Nat) : foot (start n) n=low n := by
  unfold foot start low time
  omega

theorem top (n : Nat) : reader (start n) n=1 := by
  unfold reader start
  omega

theorem program (a : Bool) (s : Tape) (n : Nat) : Loaded (seed a s n) (start n) a s n := by
  apply (loaded a s n).copy
  intro i lo _
  rw [seed,if_neg (by rw [←bottom];unfold foot;omega),show start n+i-start n=0+i by omega]

theorem blank (a : Bool) (s : Tape) (n : Nat) : Closed (seed a s n) (start n) := by
  intro z hi
  rw [seed,if_neg (by rw [←bottom];unfold foot;omega)]
  exact Braid.blank _ _ _ (by omega)

private theorem pairs_eq (p : Rail) (q : Pair) (i : Nat) :
    Watched.Control.pairs p q i=Decade.pairs p q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Watched.Control.pairs,Decade.pairs,ih];rfl

private theorem steady {p : Rail} {n : Nat} (h : Stable p n) (q : Pair) :
    Stable (pull p q) (n+5) := by
  intro j
  rw [pull,pairs_eq,show j+(n+5)+1=j+(n+6) by omega]
  exact h.pulled q j

theorem fixed (t i : Nat) : Stable (wind t i) (364+5*i) := by
  induction i with
  | zero =>
    intro j
    rw [wind,terminal,if_neg (by omega),if_neg (by omega),if_neg (by omega),alt]
    exact decide_eq_decide.mpr (by omega)
  | succ i ih =>
    rw [wind,show 364+5*(i+1)=364+5*i+5 by omega]
    exact steady ih _

theorem wall (a : Bool) (s : Tape) (n i : Nat) :
    seed a s n (low n-1-↑(i+length n:Nat))=alt i := by
  rw [seed,if_pos (by omega),show (low n-1-(low n-1-↑(i+length n:Nat))).toNat=
    i+length n by omega]
  exact fixed (time n) (time n) i

theorem clock (a : Bool) (s : Tape) (n t : Nat) (le : t≤time n) :
    Left (run (seed a s n) t) (low n+↑t) (wind (time n) (time n-t)) := by
  induction t with
  | zero =>
    intro i
    rw [run,seed,if_pos (by omega),show (low n-1-(low n+↑(0:Nat)-1-↑i)).toNat=i by omega,Nat.sub_zero]
  | succ t ih =>
    have h := ih (by omega)
    rw [show time n-t=time n-(t+1)+1 by omega,wind,show time n-1-(time n-(t+1))=t by omega] at h
    have g := ((program a s n).scan (Nat.le_refl n)).2 t (by omega)
    rw [bottom,Nat.zero_add] at g
    rw [run,show low n+↑(t+1:Nat)=low n+↑t+1 by omega]
    apply h.next
    exact Prod.ext (by simpa [rays] using (g 0 (by decide)).symm) (g 1 (by decide)).symm

theorem arrive (a : Bool) (s : Tape) (n : Nat) :
    Left (run (seed a s n) (time n)) 1 terminal ∧
      Has (run (seed a s n) (time n)) 1 10 (tag (control a s n)) := by
  have h := clock a s n (time n) (Nat.le_refl _)
  have u := ((program a s n).scan (Nat.le_refl n)).1.address
  rw [show low n+↑(time n)=1 by unfold low;omega,Nat.sub_self,wind] at h
  rw [top] at u
  exact ⟨h,u⟩

end Rule30.Quick.Seven.Library.Braid.Cap
