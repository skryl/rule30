import Rule30.TwiceArithmetic

/-!
Use zero digits between active cells. They preserve the single
propagating borrow. The spacing function is inherited from Diamond.
-/
namespace Rule30.Twice
open Diamond (Digits borrow slot span sparse tape)
open Diagonal.Packets.Ground (right)

def spaced (p : Digits) : Digits := fun k => !(sparse (tape p) k).2

theorem found (p : Digits) (i : Nat) : spaced p (slot i)=p i := by
  simp [spaced,Diamond.found,tape]

theorem zero (p : Digits) {j : Nat} (h : ∀ i,slot i=j → p i=false) :
    spaced p j=false := by
  have e : sparse (tape p) j=Diamond.idle := by
    apply Diamond.filler
    intro i hi
    rw [tape,h _ hi];rfl
  rw [spaced,e];rfl

theorem embedded (p : Digits) : tape (spaced p)=sparse (tape p) := by
  funext j
  by_cases h : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := h
    rw [Diamond.found,tape,tape,found]
  have e : sparse (tape p) j=Diamond.idle :=
    Diamond.filler _ (fun i hi => False.elim (h ⟨i,hi⟩))
  rw [tape,spaced,e];rfl

theorem encoded (p : Digits) (i : Nat) :
    borrow (spaced p) true (slot i)=borrow p true i := by
  rw [borrow,embedded,Diamond.encoded]
  rfl

def array (d : Digits) := seed (d 0) (spaced (rest d))

def ray : Nat → Int
  | 0 => 24
  | i+1 => addr (slot i)

theorem initial (d : Digits) (i : Nat) : array d (ray i)=d i := by
  cases i with
  | zero => exact (raw_input _ _ 0).1
  | succ i => exact (raw_input _ _ (slot i)).2.trans (found _ _)

theorem finite (d : Digits) (n : Nat) (h : ∀ i≥n+1,d i=false) :
    (∀ j<edge (slot n),array d j=left j) ∧ (∀ j≥62,array d j=false) := by
  constructor
  · apply fixed
    intro j hj
    apply zero
    intro i hi
    apply h
    by_cases a : i<n
    · have := Diamond.growing a;omega
    omega
  exact blank _ _

def date (n m : Nat) := clock (slot n)+span (slot n)*m

theorem align {i n : Nat} (h : i≤n) : span (slot i) ∣ clock (slot n)-clock (slot i) := by
  induction n with
  | zero => rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i≤n := by omega
    have u := Diamond.monotone le
    have d : span (slot i) ∣ span (slot n) :=
      Nat.pow_dvd_pow 2 (by omega : 512+436*slot i≤512+436*slot n)
    have e : clock (slot (n+1))=clock (slot n)+264*span (slot n) := by
      unfold clock;rw [slot];omega
    rw [show clock (slot (n+1))-clock (slot i) =
      clock (slot n)-clock (slot i)+264*span (slot n) by
        rw [e];unfold clock;omega]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd d _)

theorem repeat_at (u : Bool) (p : Digits) (k t m : Nat) (i : Int)
    (ge : addr k≤i) :
    right (seed u p) (t+span k*m) i=right (seed u p) t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← ih]
    have e := Cascade.prefix_period (seed u p) 61 (fun j h => blank u p j (by omega))
      (512+436*k) (t+span k*m) (61-i) (by unfold addr edge at ge;omega)
    unfold Cascade.frame at e
    rw [show 61+↑(t+span k*m+2^(512+436*k):Nat)-(61-i)=i+↑(t+span k*m+span k:Nat)
        by unfold span;omega,
        show 61+↑(t+span k*m:Nat)-(61-i)=i+↑(t+span k*m:Nat) by omega] at e
    exact e

theorem sync (u : Bool) (p : Digits) (m : Nat) {i n : Nat} (h : i≤n)
    (t : Nat) (j : Int) (ge : addr (slot i)≤j) :
    right (seed u p) (date n m+t) j=right (seed u p) (clock (slot i)+t) j := by
  have z := Diamond.monotone h
  have le : clock (slot i)≤date n m := by unfold date clock;omega
  have div : span (slot i) ∣ span (slot n) :=
    Nat.pow_dvd_pow 2 (by omega : 512+436*slot i≤512+436*slot n)
  have e : span (slot i) ∣ date n m-clock (slot i) := by
    rw [show date n m-clock (slot i)=clock (slot n)-clock (slot i)+span (slot n)*m by
      unfold date clock;omega]
    exact Nat.dvd_add (align h) (Nat.dvd_mul_right_of_dvd div _)
  obtain ⟨v,hv⟩ := e
  rw [show date n m+t=clock (slot i)+t+span (slot i)*v by omega]
  exact repeat_at _ _ _ _ _ _ ge

end Rule30.Twice
