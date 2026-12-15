import Rule30.WatchHeadCanalDockSource

/-! A fixed pair of misses costs 27 units of the current
binary scale. The next scale is 64 times as large. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Age.Writes (prog goal)

def costPairs : Nat → Nat
  | 0 => 0
  | j+1 => 27+64*costPairs j

def opening (n m : Nat) := 1+4*2^(6*m+3*n)
def time (n m : Nat) := 2*opening n m
def offset (j : Nat) := 16*costPairs j
def strobe (n m j : Nat) := opening n m+8*costPairs j
def address (j : Nat) := 6*j+4

theorem later {i j : Nat} (h : i<j) : offset i<offset j := by
  have q : costPairs i<costPairs j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [costPairs]
      by_cases e : i=j
      · subst i;omega
      have := ih (by omega)
      omega
  unfold offset;omega

theorem aligned (n m j : Nat) : 2*strobe n m j=time n m+offset j := by
  unfold strobe time offset;omega

theorem duration (a d j : Nat) :
    Latch.Scan.span prog a d (zeros (2*j))=2^a*costPairs j := by
  induction j generalizing a d with
  | zero => rw [costPairs,Nat.mul_zero];rfl
  | succ j ih =>
    have z : zeros (2*(j+1))=false::false::zeros (2*j) := by
      simp [zeros,show 2*(j+1)=2*j+1+1 by omega,List.replicate_succ]
    rw [z]
    simp only [Latch.Scan.span,show ∀ i, production prog i false=[] from fun _ => rfl,
      show body []=0 by decide,List.length_nil,Nat.mul_zero,Nat.add_zero,ih]
    rw [skip,skip,Nat.pow_succ 2 a,Nat.pow_succ 2 (a+3),
      show a+3+3=a+6 by omega,Nat.pow_add 2 a 3,Nat.pow_add 2 a 6,costPairs,
      Nat.mul_add,←Nat.mul_assoc]
    simp only [if_false,Bool.false_eq_true,show 2^6=64 by decide]
    omega

theorem elapsed (n m j : Nat) :
    Latch.Scan.span prog 0 (3*(2*m+n)) (prior j)=strobe n m j := by
  rw [prior,Latch.Scan.span]
  simp only [show production prog 0 true=[false] from rfl,skip,if_true,show body [false]=4 by decide,
    duration,show 3*(2*m+n)=6*m+3*n by omega]
  unfold strobe opening
  omega

variable {w : Word} {j n : Nat} {x : Fast.Clock}

theorem live (p : x.Loaded prog) (e : x.E=launch 0 (input n w))
    (h : Grid.ready w j) (l : j<w.length) :
    Age.Run prog x 0 (2*j+1) (strobe n w.length j) := by
  obtain ⟨b,v,_,u⟩ := splitAt n h l
  have a : x.E+0=launch 0 (prior j++b::v) := by rw [←u,e,Nat.add_zero]
  have q := Edge.route p a
  rw [←u,Queue.limit,length,priorSize,Nat.zero_add,Nat.zero_add,elapsed] at q
  exact q

theorem state (p : x.Loaded prog) (e : x.E=launch 0 (input n w))
    (h : Grid.ready w j) (l : j<w.length) :
    x.State (iterateSource CTS.next (source n w) (2*j+1)) (strobe n w.length j) :=
  (live p e h l).endState (x.start e)

theorem active (p : x.Loaded prog) (e : x.E=launch 0 (input n w))
    (h : Grid.ready w j) (l : j<w.length) :
    let s := iterateSource CTS.next (source n w) (2*j+1)
    let u := strobe n w.length j
    (x.Mark 2 1 (x.row u) ↔ w[j]=true) ∧ ∃ d, x.RawMove (Fast.shape prog) (x.row u) d ∧
      0<d ∧ x.State (CTS.next s) (u+d) := by
  intro s u
  have a := state p e h l
  obtain ⟨g,r⟩ := x.rawTransition p a
  have q : ¬CTS.halted s := by
    intro z
    have v := (history n h l).2.1
    change s.tape.head?=_ at v
    rw [show s.tape=[] from z,List.getElem?_eq_getElem l] at v
    contradiction
  obtain ⟨d,f⟩ := g.mpr q
  have v := now n h l
  rw [List.getElem?_eq_getElem l,Option.some.injEq] at v
  exact ⟨(x.mark (p:=goal) a).symm.trans v,d,f,r d f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
