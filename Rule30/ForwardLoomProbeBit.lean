import Rule30.ForwardLoomProbeFree

/-! A zero separator of any length gives access to the next cell
at the earliest physically possible tick. Its entire eastern suffix
is unrestricted. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control
open Motion.Vault.Ray (walk readout letter hop_bit)
open Seam (LeftOf doubleLow firstGap)

theorem zero (i t : Nat) : (walk 0 t).testBit i=false := by
  induction t generalizing i with
  | zero => simp [walk]
  | succ t ih => rw [walk,hop_bit,ih,ih,ih];rfl

theorem front (n t i : Nat) (l : i+2*t≤n) :
    (walk (2^n) t).testBit i=decide (i+2*t=n) := by
  induction t generalizing i with
  | zero =>
    rw [walk,Nat.testBit_two_pow]
    simp [eq_comm]
  | succ t ih =>
    rw [walk,hop_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      decide_eq_false (by omega : ¬i+2*t=n),
      decide_eq_false (by omega : ¬i+1+2*t=n),
      show i+2+2*t=i+2*(t+1) by omega]
    simp [localRule]

theorem pin (n : Nat) :
    Split 0 (2^n) (n/2) ∧ stop (n/2) (extra 0 (2^n) (n/2))=n := by
  have h (u : Nat) (e : u<n/2) : readout 0 u=readout (2^n) u := by
    rw [readout,readout,letter,letter,zero,zero,front _ _ _ (by omega),
      front _ _ _ (by omega),decide_eq_false (by omega : ¬0+2*u=n),
      decide_eq_false (by omega : ¬1+2*u=n)]
  refine ⟨⟨h,?_⟩,?_⟩
  · rw [readout,readout,letter,letter,zero,zero,front _ _ _ (by omega)]
    by_cases a : 0+2*(n/2)=n
    · rw [decide_eq_true a];simp
    rw [front _ _ _ (by omega),decide_eq_true (by omega : 1+2*(n/2)=n)];simp
  rw [extra,readout,readout,letter,letter,zero,front _ _ _ (by omega)]
  by_cases a : 0+2*(n/2)=n
  · rw [decide_eq_true a];simp [stop];omega
  rw [decide_eq_false a];simp [stop];omega

def address (n : Nat) := west 0 (2^n) (n/2)

theorem address_tail (n : Nat) : Fixed (address n) (4*(n+1)) := by
  have a := fixed 0 (2^n) (n/2)
  rw [(pin n).2] at a
  exact a

theorem isolated {X : Row} (n : Nat)
    (h : ∀i : Nat,X (-↑i)=address n i)
    (e : ∀i : Nat,i<n → X (1+↑i)=false) :
    (X (1+↑n)=true → firstGap X n) ∧
    (X (1+↑n)=false → ¬doubleLow X) := by
  have z (v : Nat) (t : X (1+↑n)=v.testBit n)
      (a : ∀i<n,v.testBit i=false) : LeftOf X (build (address n) v) (↑n+1) := by
    intro i l
    by_cases j : i≤0
    · obtain ⟨r,rfl⟩ : ∃r : Nat,i= -↑r := ⟨(-i).toNat,by omega⟩
      rw [h,Watched.Control.left]
    obtain ⟨r,rfl⟩ : ∃r : Nat,i=1+↑r := ⟨(i-1).toNat,by omega⟩
    rw [Watched.Control.right]
    by_cases f : r=n
    · rw [f,t]
    rw [e _ (by omega),a _ (by omega)]
  have d := (pin n).1.signal
  rw [(pin n).2] at d
  constructor
  · intro q
    apply loud_side _ d.2.1
    apply z
    · rw [q,Nat.testBit_two_pow];simp
    intro i l
    rw [Nat.testBit_two_pow,decide_eq_false (by omega)]
  intro q
  have b := z 0 (by simp [q]) (by simp)
  rw [←Int.natCast_succ] at b
  exact quiet_side b d.1 (fun _ l => d.2.2.2 _ l)

end Rule30.ForwardLoom.Probe
