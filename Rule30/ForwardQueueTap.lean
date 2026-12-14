import Rule30.ForwardTrace
import Rule30.CompassQueueBoundary

/-!
Transport a tap of the original Queue to a fixed absolute site.
Once the lower j ranks are aligned, one raw sample gives the exact
moving value up to a sign. A reference determines the sign using
only the fixed program, depth and elapsed strobe count.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (Panel panel code install launch)
open Pulse (Word)
open CTS (Program)

abbrev Sensor := Nat → Bool

def column (x : Row) (site : Int) : Sensor := fun t => run x t site

def date (q : Panel) (site : Int) (j : Nat) := (site-q.tap j).toNat

def opposite (e j : Nat) := (2^(j+1)-e%2^(j+1))%2^(j+1)

def calibration (q : Panel) (site : Int) (e j : Nat) :=
  column (q.stream (opposite e j)) site (date q site j)

def sample (q : Panel) (site : Int) (s : Sensor) (e j : Nat) :=
  s (date q site j) ^^ calibration q site e j

theorem phase (e j : Nat) :
    opposite e j < 2^(j+1) ∧ 2^(j+1) ∣ opposite e j+e := by
  have h := Nat.mod_lt e (Nat.two_pow_pos (j+1))
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  rw [opposite,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,←Nat.add_mod_mod,
    Nat.sub_add_cancel (Nat.le_of_lt h),Nat.mod_self]

theorem encoded (p : Program) (w : Word) :
    (code p).row w=(panel p).stream (launch 0 w) := Queue.encoded p w

theorem clearance (p : Program) (j : Nat) : (panel p).tap j<0 := by
  obtain ⟨a,b,_⟩ := (panel p).geometry j
  have h : (panel p).source = -2 := rfl
  omega

variable {q : Panel} {site : Int} {e j k s : Nat}

theorem order (h : q.tap j≤site) (l : j<k) : date q site j<date q site k := by
  have := q.decreasing l
  unfold date
  omega

theorem bound (h : q.tap 0≤site) (n : Nat) : q.tap n≤site := by
  cases n with
  | zero => exact h
  | succ n => exact Int.le_trans (Int.le_of_lt (q.decreasing (by omega : 0<n+1))) h

/-- Adding an odd multiple of 2^j produces the first possible
distinction at the indicated absolute site. -/
theorem first (s j k : Nat) (a : q.tap j≤site) (r : k%2=1) :
    FirstAt (q.stream (s+2^j*k)) (q.stream s) site (date q site j) := by
  have h : Rightmost (q.stream (s+2^j*k)) (q.stream s) (q.tap j) := by
    refine ⟨?_,q.periodic s j k⟩
    rw [q.stride,decide_eq_true r,Bool.xor_true]
    simp
  exact h.reaches a

theorem transport (a : q.tap j≤site) (u : 2^j ∣ s+e) :
    sample q site (column (q.stream s) site) e j = q.stream (s+e) (q.tap j) := by
  obtain ⟨n,v⟩ := u
  obtain ⟨m,w⟩ := (phase e j).2
  let r := opposite e j
  have z : r+e=2^j*(2*m) := by
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    exact w
  have g : s+2^j*(2*m)=r+2^j*n := by omega
  have h : ∀ i>q.tap j, q.stream s i=q.stream r i := by
    intro i p
    rw [←q.periodic s j (2*m) i p,g,q.periodic r j n i p]
  have f : q.stream s (q.tap j) = (q.stream r (q.tap j) ^^ decide (n%2=1)) := by
    have l := congrArg (fun t => q.stream t (q.tap j)) g
    simp only [q.stride,decide_eq_false (by omega : ¬(2*m)%2=1),Bool.xor_false] at l
    exact l
  have p : q.tap j + (date q site j : Int) = site := by unfold date;omega
  unfold sample column calibration
  rw [column,column_xor h p,f,v,q.active]
  exact (show ∀ x y : Bool, (x ^^ y ^^ x)=y by decide) _ _

/-- A stationary column also tests any complete clearance by comparing
a prefix of its samples with predetermined signs. -/
theorem clear (a : q.tap 0≤site) (s e j : Nat) :
    q.clear j (q.stream (s+e))=true ↔
      ∀ i<j, sample q site (column (q.stream s) site) e i=false := by
  rw [q.reset]
  induction j with
  | zero => simp
  | succ j ih =>
    constructor
    · intro h i t
      have p : 2^(i+1) ∣ s+e := Nat.dvd_trans (Nat.pow_dvd_pow 2 t) h
      have r : 2^i ∣ s+e := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) p
      rw [transport (bound a _) r]
      obtain ⟨m,u⟩ := p
      rw [u,Nat.pow_succ,Nat.mul_assoc,q.active]
      exact decide_eq_false (by omega)
    intro h
    have p := ih.mpr fun i g => h i (by omega)
    have z := h j (by omega)
    rw [transport (bound a _) p] at z
    obtain ⟨m,w⟩ := p
    rw [w,q.active] at z
    have := of_decide_eq_false z
    refine ⟨m/2,?_⟩
    rw [w,Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]

end Rule30.ForwardQueue
