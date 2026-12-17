import Rule30.PentaTollSwiftWakeRulerEffect

/-!
A second detector travels continuously. The position advances one
site or stays put. Its only four taps are two relative to the current
site and two relative to the previous site. On any step of speed one,
Rule 30 itself forbids the pattern. The detector never asks for the
speed, the date or the occurrence of a power of two.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1600000

def glide (t : Nat) : Int := ↑t-↑((t-2).log2)

def watch (x : Row) (t : Nat) :=
  0<t ∧ run x t (glide t)=true ∧ run x t (glide t+6)=false ∧
    run x (t-1) (glide (t-1)+6)=false ∧ run x (t-1) (glide (t-1)+8)=true

variable {x : Row} {t k : Nat}

theorem stops (a : 0<k) :
    glide (2^k+2)=glide (2^k+1) ∧ glide (2^k+2)=path (date k 0) := by
  have b := Nat.lt_two_pow_self (n:=k)
  have n : 2^k-1≠0 := by omega
  have l : k-1≤(2^k-1).log2 := (Nat.le_log2 n).mpr
    (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega)))
  have u : (2^k-1).log2<k := (Nat.log2_lt n).mpr (by omega)
  rw [glide,glide,Nat.add_sub_cancel,Nat.log2_two_pow,
    show 2^k+1-2=2^k-1 by omega,location,date]
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
  exact ⟨by omega,trivial⟩

theorem movement (h : 0<t) :
    glide t=glide (t-1)+1 ∨ ∃ k,0<k ∧ t=2^k+2 := by
  by_cases s : t≤3
  · left
    rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl <;> simp [glide,show Nat.log2 1=0 from Nat.log2_two_pow (n:=0)]
  have n : t-2≠0 := by omega
  have m : t-3≠0 := by omega
  have a := Nat.log2_self_le n
  by_cases d : 2^(t-2).log2=t-2
  · right
    refine ⟨(t-2).log2,?_,by omega⟩
    exact (Nat.le_log2 n).mpr (show 2^1≤t-2 by omega)
  have b := (Nat.le_log2 m).mpr (show 2^(t-2).log2≤t-3 by omega)
  have c := (Nat.le_log2 n).mpr (show 2^(t-3).log2≤t-2 by
    have := Nat.log2_self_le m;omega)
  left;rw [glide,glide,show t-1-2=t-3 by omega];omega

theorem speed (t : Nat) :
    glide (t+1)=glide t ∨ glide (t+1)=glide t+1 := by
  rcases movement (Nat.succ_pos t) with a|⟨k,l,d⟩
  · right;simpa using a
  left
  rw [show t+1=2^k+2 from d,show t=2^k+1 by omega,(stops l).1]

theorem onlyStops (g : watch x t) : ∃ k,0<k ∧ t=2^k+2 := by
  obtain ⟨a,_,u,v,r⟩ := g
  rcases movement a with m|d
  · have e := Stream.sent (run x (t-1)) (glide (t-1)+6)
    rw [←run_add,Nat.sub_add_cancel a,show glide (t-1)+6+1=glide t+6 by omega,
      show glide (t-1)+6+2=glide (t-1)+8 by omega,u,v,r] at e
    simp at e
  exact d

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
