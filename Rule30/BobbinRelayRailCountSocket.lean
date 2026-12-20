import Rule30.BobbinRelayRailCountSynchronize

/-!
At each size N, independently choose an operand i and a query q
with q ≤ i ≤ N. The raw answer to equality appears at one time
and place determined solely by N. Both exteriors are blank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
open RingScan Carry Shadow.Control
set_option Elab.async false

def bits (N i : Nat) : Program := fun t => decide (9*N-9*i≤t)

theorem number (N i m : Nat) : Stream.value (bits N i) m=m-(9*N-9*i) := by
  induction m with
  | zero => exact Nat.zero_sub _ |>.symm
  | succ m ih =>
    rw [Stream.step,ih,select,bits]
    split
    · simp at *;omega
    · simp at *;omega

def request (N q : Nat) :=
  withdraw (9*(N+q)) (input (pad (276*q) base))
def plan (N i q : Nat) := init (charge (bits N i) 0 (18*N) (request N q))
def depth (N : Nat) := 288*N+11
def ray (N : Nat) := 31+1980*N
def width (N : Nat) := 58+1980*N
def seed (N i q : Nat) := Rec.concat (plan N i q) (width N) dark
def time (N : Nat) := date (width N) (depth N)
def site (N : Nat) : Int := ↑(time N)-↑(ray N)
def output (N : Nat) (x : Tape) := run (row x) (time N) (site N)

variable {N i q : Nat}

theorem evaluate (lo : q≤i) (hi : i≤N) :
    passes (plan N i q) (depth N) (ray N)=(i==q) := by
  have h := charged (s:=request N q) (bits N i) 0 (18*N) (start _)
  change Ready (passes (plan N i q) (8*(18*N))) (7+60*(18*N))
    (Stream.value (bits N i) (18*N)) (request N q) at h
  rw [number,request] at h
  have e := paid (9*(N+q)) h (by omega)
  have a := ordinary e
  have t := read (delay (straighten a) (N-q))
  rw [←passes_add,←passes_add,←passes_add,←passes_add,
    show 8*(18*N)+(8*(9*(N+q))+(8+(72*(N-q)+3)))=depth N by unfold depth;omega,
    show 7+60*(18*N)+4*(9*(N+q))+15+3*(276*q)+864*(N-q)+9=ray N
      by unfold ray;omega] at t
  rw [t,positive,Bool.not_not]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem result (lo : q≤i) (hi : i≤N) : output N (seed N i q)=(i==q) := by
  have e (j : Nat) (l : j<width N) : seed N i q j=plan N i q j := if_pos l
  have h : ray N<width N := by unfold ray width;omega
  have a := observe (seed N i q) (width N) (depth N) (ray N)
    (by unfold width depth;omega) h
  simpa only [output,time,site,atTime,Cascade.frame,Int.zero_add] using
    a.trans ((Rec.equalPasses e _ _ h).trans (evaluate lo hi))

theorem exterior (N i q : Nat) (j : Int) (h : 0<j ∨ j≤ -↑(width N)) :
    row (seed N i q) j=false := by
  rw [row]
  split
  · rfl
  exact if_neg (by omega : ¬(-j).toNat<width N)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
