import Rule30.ForwardLoomBobbinCubicRoute
import Rule30.CyclicScanBobbinCircuitBoard

/-! Place the delayed pulses at any residue, on a predetermined layout. A whole board can be delayed while preserving each variable exactly once per occurrence. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

def route : Nat → Digit → Strip
  | 0,r => ⟨[],r,[]⟩
  | k+1,r =>
    if r=3 then timer (k+1) else
    if r=4 then
      ⟨(timer k).fill (guard r),if k%2=0 then 1 else 2,(timer k).fill (5-guard r)⟩
    else ⟨[],if k%2=1 then r else (if r=1 then 2 else if r=2 then 1 else 0),[]⟩

theorem plain (n : Nat) (r : Digit) (a : r≠3) (b : r≠4) (i : Nat) :
    Runs (n+1) ((route (n+1) r).fill i) (List.replicate i r) := by
  have l : (r=0 ∨ r=1 ∨ r=2) := by revert b a;decide +revert +kernel
  have h : Low (List.replicate i r) := by
    induction i with
    | zero => exact low_nil
    | succ i ih =>
      rw [List.replicate_succ]
      exact (low_single r (by rcases l with rfl|rfl|rfl <;> decide)).join ih
  rw [route,if_neg a,if_neg b,Strip.fill,List.nil_append,List.append_nil]
  by_cases v : n%2=1
  · rw [if_pos v]
    have t := h.keep ((n+1)/2)
    rwa [show 2*((n+1)/2)=n+1 by omega] at t
  rw [if_neg v]
  have t := h.keep (n/2)
  rw [show 2*(n/2)=n by omega] at t
  have e : send 0 [if r=1 then 2 else if r=2 then 1 else 0]=⟨0,[r]⟩ := by
    rcases l with rfl|rfl|rfl <;> rfl
  have z := (Runs.step (span _ _ _ e i)).chain t
  rwa [Nat.add_comm 1 n] at z

theorem routed (n : Nat) (r : Digit) (i : Nat) :
    Runs n ((route n r).fill i) (List.replicate i r) := by
  cases n with
  | zero => rw [route,Strip.fill,List.nil_append,List.append_nil];rfl
  | succ k =>
    by_cases a : r=3
    · rw [route,if_pos a,a];exact timed _ _
    by_cases b : r=4
    · rw [route,if_neg a,if_pos b]
      exact (((timed k (guard r)).append (constant k i)).append
        (timed k (5-guard r))).chain (gate r i)
    exact plain k r a b i

def overhead (n : Nat) := 2*limit n+5

theorem width (n : Nat) (r : Digit) : (route n r).width≤overhead n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [route,overhead];split
    · have := small (k+1);omega
    split
    · rw [Strip.width,length,length]
      have h := small k
      have l : limit k≤limit (k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
      have g : guard r<5 := Nat.mod_lt _ (by decide)
      omega
    exact Nat.zero_le _

variable {ι : Type}

def socket (n : Nat) (x : Pin ι) : Board ι :=
  let s := route n x.digit
  onWire (.bit true) s.front++[⟨s.mark,x.wire⟩]++onWire (.bit true) s.back

theorem one (σ : ι → Bool) (n : Nat) (x : Pin ι) :
    Runs n (values σ (socket n x)) (values σ [x]) := by
  rw [socket]
  rw [values.append,values.append,onWire.read,onWire.read,Input.read,if_pos rfl]
  simp only [values,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases e : x.wire.read σ
  · exact routed n x.digit 0
  exact routed n x.digit 1

def delay (n : Nat) (b : Board ι) := b.flatMap (socket n)

theorem recover (σ : ι → Bool) (n : Nat) (b : Board ι) :
    Runs n (values σ (delay n b)) (values σ b) := by
  induction b with
  | nil => exact Runs.neutral _
  | cons x b ih =>
    rw [delay,List.flatMap_cons,←delay,values.append]
    have t := (one σ n x).append ih
    rw [←values.append σ [x] b] at t
    exact t

theorem size (n : Nat) (b : Board ι) :
    (delay n b).length≤(overhead n+1)*b.length := by
  induction b with
  | nil => simp [delay]
  | cons x b ih =>
    have h : (socket n x).length=(route n x.digit).width+1 := by
      simp [socket,Strip.width,onWire];omega
    rw [delay,List.flatMap_cons,←delay,List.length_append,h,List.length_cons,Nat.mul_succ]
    have := width n x.digit
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
