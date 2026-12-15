import Rule30.TwoRaySurvey

/-!
A single external clock operating on a finite-support bound and an
actual board. Every instruction reads the program and counts anew.
Observation is at the first later occurrence of the successor record
after the physical 14-tick test. Nothing is written by the observer.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler Transit.Front
open Stored (room place)
variable {m : Nat}

def Board.finish (s : Board) (p : Table m) (i : Nat) := !(s.out p true i || s.out p false i)

def Board.span (s : Board) (p : Table m) :=
  8+m+2*Fast.scan (s.finish p) 0 (s.width+2)+ROM.length m

def Board.request (s : Board) (p : Table m) :=
  Stored.insert p (pack p (s.next p) (s.out p true) (s.out p false))

def Board.wait (s : Board) (w : Tape) (n : Nat) :=
  find s.row 1 s.tap 0 15 w n

def Board.delay (s : Board) :=
  let p := ROM.decode s.memory s.labels
  15+s.wait (s.request p) (s.span p)

def Board.advance (s : Board) := s.after s.delay

variable {p : Table m} {c : State m} {s : Board}

theorem Ready.length (h : Ready s p c) (x : Bool) : count c x≤s.width+1 := by
  apply Classical.byContradiction
  intro g
  have b : s.bead m x (s.width+1)=true :=
    (h.bead x (by omega)).trans (decide_eq_true (by omega))
  have a := h.bound b
  cases x <;> simp [index,place] at a <;> split at a <;> omega

theorem Ready.span (h : Ready s p c) : s.span p=room (step p c) := by
  let n := max (step p c).x (step p c).y
  have limit : n≤s.width+2 := by
    have a : c.x≤s.width+1 := h.length true
    have b : c.y≤s.width+1 := h.length false
    unfold n
    rw [step]
    cases p c.pc <;> simp only <;> first | omega | split <;> simp only <;> omega
  have e (i : Nat) : s.finish p i=decide (n≤i) := by
    rw [Bool.eq_iff_iff]
    simp [Board.finish,h.out,unary,count,n]
    omega
  have b : Odometer.first (s.finish p) (s.width+2)=n := by
    obtain ⟨d,l,q⟩ := Odometer.first_spec (s.finish p) (s.width+2)
    by_cases y : n<Odometer.first (s.finish p) (s.width+2)
    · have u : s.finish p n=false := l _ y
      rw [e,decide_eq_true (Nat.le_refl _)] at u
      contradiction
    by_cases u : n≤Odometer.first (s.finish p) (s.width+2)
    · omega
    have := q ((e _).trans (decide_eq_false u))
    omega
  rw [Board.span,Fast.scan_eq,b]
  rfl

theorem Ready.request (h : Ready s p c) :
    s.request p=Stored.insert p (code p (step p c)) := by
  rw [Board.request,h.next,h.out,h.out]
  rfl

theorem Calibrated.visit (h : Calibrated s) (w : Tape) (n : Nat) :
    s.wait w n<2^n ∧ Agree n (s.after (15+s.wait w n)).read w := by
  have e := h.rays.finds 0 15 n w
  refine ⟨e.1,fun i l => ?_⟩
  rw [Board.read,h.stable]
  simpa only [Board.wait,Board.after,sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using e.2 i l

theorem Calibrated.first (h : Calibrated s) (w : Tape) (n d : Nat)
    (a : Agree n (s.after (15+d)).read w) : s.wait w n≤d := by
  by_cases l : d<2^n
  · apply Nat.le_of_eq
    apply h.rays.unique l
    intro i b
    have f := a i b
    rw [Board.read,h.stable] at f
    simpa only [Board.after,sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using f
  have := (h.visit w n).1
  omega

theorem Ready.delay (h : Ready s p c) :
    s.delay=15+s.wait (Stored.insert p (code p (step p c))) (room (step p c)) := by
  unfold Board.delay
  dsimp only
  rw [h.labels,ROM.recover h.rom,h.request,h.span]

theorem Ready.cost (h : Ready s p c) :
    14<s.delay ∧ s.delay<15+2^room (step p c) := by
  rw [h.delay]
  have e := (h.visit (Stored.insert p (code p (step p c))) (room (step p c))).1
  omega

theorem Ready.advance (h : Ready s p c) : Ready s.advance p (step p c) := by
  refine ⟨h.toCalibrated.after _,?_⟩
  rw [Board.advance,h.delay]
  exact (h.visit _ _).2

theorem Ready.trajectory (h : Ready s p c) (n : Nat) :
    Ready (iterateSource Board.advance s n) p (iterateSource (step p) c n) := by
  induction n generalizing s c with
  | zero => exact h
  | succ n ih => exact ih h.advance

def Board.clock (s : Board) : Nat → Nat
  | 0 => 0
  | n+1 => s.delay+s.advance.clock n

theorem Board.observed (s : Board) (n : Nat) :
    iterateSource Board.advance s n=s.after (s.clock n) := by
  induction n generalizing s with
  | zero => simp [iterateSource,clock,after,origin]
  | succ n ih =>
    rw [iterateSource,ih,clock,advance,after,after,after,add]
    congr 1
    dsimp only
    omega

theorem Ready.correct (h : Ready s p c) :
    Halts (step p) (stopped p) c ↔ ∃ n, frame s.row (s.clock n) (s.tap 6)=true := by
  apply exists_congr
  intro n
  have e := (h.trajectory n).halt
  rw [Board.observed,Board.read,h.stable] at e
  exact e.symm

end Rule30.Two.Ray.Field
