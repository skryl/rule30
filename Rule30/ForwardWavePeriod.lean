import Rule30.ForwardEdge
import Rule30.ForwardDelayLane

/-!
A binary trace with dyadic period and a genuine half-period discrepancy.
A bounded word recognizes exactly one phase, at every tick.
-/
namespace Rule30.ForwardWave

def Repeat (f : Nat → Bool) (p : Nat) := ∀ t, f (t+p)=f t

def Least (f : Nat → Bool) (p : Nat) := ∀ d, Repeat f d ↔ p ∣ d

variable {f : Nat → Bool} {p d k s t : Nat}

theorem Repeat.multiple (e : Repeat f p) (n : Nat) : Repeat f (p*n) := by
  intro t
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,e _,ih]

theorem Repeat.of_dvd (e : Repeat f p) (h : p ∣ d) : Repeat f d := by
  obtain ⟨n,rfl⟩ := h
  exact e.multiple n

theorem dyadic (e : Repeat f (2^(k+1))) (g : ¬ Repeat f (2^k)) :
    Least f (2^(k+1)) := by
  intro d
  refine ⟨fun u => ?_,e.of_dvd⟩
  by_cases z : d=0
  · rw [z]
    exact Nat.dvd_zero _
  obtain ⟨i,m,rfl⟩ := Ruler.decompose d (by omega)
  by_cases h : k<i
  · exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
  exfalso
  apply g
  intro a
  have v : 2^i*(2*m+1)*2^(k-i)=2^k+2^(k+1)*m := by
    rw [Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ,
      Nat.mul_succ,←Nat.mul_assoc,Nat.add_comm]
  have l := u.multiple (2^(k-i)) a
  rw [v,←Nat.add_assoc,e.multiple m _] at l
  exact l

/-- A literal run of p samples. No sample positions outside this run are tested. -/
def word (f : Nat → Bool) (p t : Nat) := (List.range p).map fun i => f (t+i)

theorem Repeat.agree (e : Repeat f p) (u : 0<p) (a : word f p s=word f p t) (i : Nat) :
    f (s+i)=f (t+i) := by
  have v := congrArg (fun (l : List Bool) => l[i%p]?) a
  have h := Nat.mod_lt i u
  simp only [word,List.getElem?_map,List.getElem?_range h,Option.map_some,
    Option.some.injEq] at v
  rw [←Nat.mod_add_div i p,←Nat.add_assoc,←Nat.add_assoc,e.multiple (i/p) _,
    e.multiple (i/p) _]
  exact Option.some.inj v

theorem Least.period (e : Least f p) : Repeat f p := (e p).mpr (Nat.dvd_refl _)

theorem Least.align (e : Least f p) (u : 0<p) (a : word f p s=word f p t) (l : s≤t) :
    p ∣ t-s := by
  apply (e _).mp
  intro i
  have h : s≤p*s := Nat.le_mul_of_pos_left _ u
  have v := e.period.agree u a (i+p*s-s)
  rw [show s+(i+p*s-s)=i+p*s by omega,
      show t+(i+p*s-s)=i+(t-s)+p*s by omega,e.period.multiple s _,
      e.period.multiple s _] at v
  exact v.symm

/-- Match the preceding p samples against a fixed word. Only a bounded history
of f is available. In particular the startup test needs one validity bit per
slot of the history buffer, never an unbounded time. -/
def detect (f : Nat → Bool) (p : Nat) (pattern : List Bool) (t : Nat) : Bool :=
  decide (p≤t) && word f p (t-p)==pattern

theorem Least.matches (e : Least f p) (h : s<p) :
    detect f p (word f p s) t=true ↔ ∃ k, t=p*(k+1)+s := by
  simp only [detect,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨y,v⟩
    by_cases l : s≤t-p
    · obtain ⟨k,u⟩ := e.align (by omega) v.symm l
      exact ⟨k,by rw [Nat.mul_succ];omega⟩
    have z := Nat.le_of_dvd (by omega : 0<s-(t-p)) (e.align (by omega) v (by omega))
    omega
  rintro ⟨k,rfl⟩
  rw [Nat.mul_succ]
  refine ⟨by omega,?_⟩
  dsimp only [word]
  apply congrArg (fun g : Nat → Bool => (List.range p).map g)
  funext i
  rw [show p*k+p+s-p+i=s+i+p*k by omega]
  exact e.period.multiple k _

end Rule30.ForwardWave
