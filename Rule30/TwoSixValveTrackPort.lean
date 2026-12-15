import Rule30.TwoSixValveTrackMotion

/-!
Writer port. The first successfully aligned tick supplies the
target and all requested operand samples. On a positive-width
extension, keep the newest protected target tap for one forward
window. The next trial may begin arbitrarily late.
-/
namespace Rule30.Two.Six.Valve.Track
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

structure Port where
  width : Nat
  ref : List Bool
  now : Nat

def Port.copies (u : Port) := if u.ref=[] then 1 else 2*u.ref.length

def key (s : Board) (t : Nat) : Nat → List Bool
  | 0 => []
  | i+1 => window (Pipe.live s (s.tap i)) t (2^i)

def Valid (s : Board) (u : Port) := Calibrated s ∧ u.ref=key s u.now u.width

def raw (s : Board) (z : Line) (t j : Nat) := Pipe.live s (z.sites j) t

def check (s : Board) (z : Line) (u : Port) (n : Nat) (goal : Tape) (t : Nat) :=
  pulse (Pipe.live s (z.sites (u.width-1))) u.ref t &&
    decide (∀ j : Fin n, raw s z t (u.width+j.val)=goal j.val)

/-- Give probes time to relocate after the new sites are
known, then refill the trailing window before admission. -/
def distance (z : Line) := (14-z.prev).toNat+2

def launch (u : Port) (z : Line) (lag : Nat) :=
  max (u.now+lag+3) (max z.now (u.now+u.ref.length))+distance z+u.ref.length

def claim (s : Board) (z : Line) (u : Port) (inc t : Nat) : Port :=
  ⟨u.width+inc,
    if inc=0 then u.ref else
      window (Pipe.live s (z.sites (u.width+inc-1))) t (2^(inc-1)*u.copies),t⟩

def First (x : Tape) (b t : Nat) :=
  b≤t ∧ x t=true ∧ ∀ k, b≤k → k<t → x k=false

def Move (s : Board) (u : Port) (lag n : Nat) (goal : Tape) (inc : Nat) (v : Port) :=
  ∃ z, Found s (u.width+n) z ∧ ∃ t,
    First (check s z u n goal) (launch u z lag) t ∧ v=claim s z u inc t

variable {s : Board} {z : Line} {u : Port} {n lag i j k d b t : Nat} {goal : Tape}

theorem Valid.copies (h : Valid s u) : u.copies=2^u.width := by
  rw [Port.copies,h.2]
  cases u.width with
  | zero => rfl
  | succ i =>
    have p := Nat.two_pow_pos i
    have g : window (Pipe.live s (s.tap i)) u.now (2^i)≠[] := by
      intro f
      have y := congrArg List.length f
      simp only [window,List.length_ofFn,List.length_nil] at y
      omega
    rw [key,if_neg g,window,List.length_ofFn,Nat.pow_succ,Nat.mul_comm]

theorem Valid.align (h : Valid s u) (f : Found s (u.width+n) z)
    (l : u.now≤t) (e : u.ref.length≤t) :
    pulse (Pipe.live s (z.sites (u.width-1))) u.ref t=true ↔ 2^u.width ∣ t-u.now := by
  rw [h.2] at e ⊢
  cases q : u.width with
  | zero => simp [key,pulse,prior]
  | succ i =>
    rw [q,key,window,List.length_ofFn] at e
    rw [Nat.add_sub_cancel,f.taps h.1 (by omega),key,(antiperiod h.1 i).detect e l]

theorem Valid.trial (h : Valid s u) (f : Found s (u.width+n) z)
    (l : launch u z lag≤t) :
    check s z u n goal t=true ↔
      2^u.width ∣ t-u.now ∧ ∀ j, j<n → Pipe.input s t (u.width+j)=goal j := by
  unfold launch at l
  rw [check,Bool.and_eq_true,h.align f (by omega) (by omega),decide_eq_true_eq]
  have p (j : Nat) (d : j<n) :
      raw s z t (u.width+j)=Pipe.input s t (u.width+j) := by
    rw [raw,f.taps h.1 (by omega)];rfl
  exact ⟨fun y => ⟨y.1,fun j d => (p j d).symm.trans (y.2 ⟨j,d⟩)⟩,
    fun y => ⟨y.1,fun j => (p j j.isLt).trans (y.2 j j.isLt)⟩⟩

theorem Valid.renew (h : Valid s u) (l : u.now≤t) (d : 2^u.width ∣ t-u.now) :
    key s t u.width=u.ref := by
  rw [h.2]
  cases e : u.width with
  | zero => rfl
  | succ i =>
    rw [e] at d
    have p := ((antiperiod h.1 i).iff u.now _).mpr d
    rw [Nat.add_sub_of_le l] at p
    exact p

theorem Valid.claimed (h : Valid s u) (f : Found s (u.width+n) z)
    (q : i≤n) (l : u.now≤t) (e : 2^u.width ∣ t-u.now) :
    Valid s (claim s z u i t) := by
  refine ⟨h.1,?_⟩
  cases i with
  | zero => exact (h.renew l e).symm
  | succ i =>
    simp only [claim,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,h.copies]
    rw [f.taps h.1 (by omega),←Nat.add_assoc,Nat.add_sub_cancel,key,Nat.pow_add,Nat.mul_comm]

theorem First.unique {x : Tape} (e : First x b i) (f : First x b j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (Bool.noConfusion (e.2.1.symm.trans (f.2.2 _ e.1 l)))
  · exact l
  exact False.elim (Bool.noConfusion (f.2.1.symm.trans (e.2.2 _ f.1 l)))

end Rule30.Two.Six.Valve.Track
