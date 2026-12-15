import Rule30.Center
import Rule30.DoublePulseReset

/-!
Two Boolean input trains. At the fixed site zero the quiescent level
is high. A bead in the first train lowers tick 57 of its command.
A bead in the second lowers tick 59. The left half-line is computed
from these raw inputs alone. The initial right half-line is arbitrary.

At each possible low sample the first site to the right has reset to
zero. Rule 30 can therefore be solved to the left, with no knowledge
of the right half-line. Each 64-tick command shifts both input trains
and restores the complete left representation of their tails.
-/
namespace Rule30.Double.Live

abbrev Train := Nat → Bool

def drop (b : Train) (n : Nat) : Train := fun i => b (n+i)

def level (b c : Train) (t : Nat) : Bool :=
  if t%64=57 then !b (t/64) else if t%64=59 then !c (t/64) else true

/-- The first argument after the train counts sites to the left of zero. -/
def west (a : Train) : Nat → Nat → Bool
  | 0, t => a t
  | 1, t => a (t+1) ^^ a t
  | i+2, t => west a (i+1) (t+1) ^^ (west a (i+1) t || west a i t)

def Fits (x : Row) (b c : Train) := ∀ i : Nat, x (-↑i)=west (level b c) i 0

/-- Place an arbitrary binary word beginning at physical site one. -/
def seed (b c : Train) (w : Nat) : Row :=
  fun i => if i≤0 then west (level b c) (-i).toNat 0 else w.testBit (i-1).toNat

theorem fits_seed (b c : Train) (w : Nat) : Fits (seed b c w) b c := by
  intro i
  rw [seed,if_pos (by omega),show (- -(↑i:Int)).toNat=i by omega]

theorem seed_right (b c : Train) (w : Nat) (i : Nat) :
    seed b c w (1+i)=w.testBit i := by
  rw [seed,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem level_b (b c : Train) (n : Nat) : level b c (64*n+57)=(!b n) := by
  rw [level,if_pos (by omega),show (64*n+57)/64=n by omega]

theorem level_c (b c : Train) (n : Nat) : level b c (64*n+59)=(!c n) := by
  rw [level,if_neg (by omega),if_pos (by omega),show (64*n+59)/64=n by omega]

theorem level_high (b c : Train) {t : Nat} (h : t%64≠57) (g : t%64≠59) :
    level b c t=true := by rw [level,if_neg h,if_neg g]

private theorem two_later (x : Row) (t : Nat) (high : run x (t+1) 0=true)
    (reset : run x t 1=false ∧ run x t 2=true) : run x (t+2) 1=false := by
  have e : run x (t+1) 2=true := by
    change (run x t 1 ^^ (run x t 2 || run x t 3))=_
    rw [reset.1,reset.2]; rfl
  change (run x (t+1) 0 ^^ (run x (t+1) 1 || run x (t+1) 2))=_
  rw [high,e,Bool.or_true];rfl

/-- A low sample never needs an unknown bit from the right. -/
private theorem boundary (x : Row) (b c : Train) (t : Nat)
    (past : ∀ i≤t, run x i 0=level b c i) :
    (run x t 0 || run x t 1)=level b c t := by
  have reset (n : Nat) (l : 64*n+57≤t) :
      run x (64*n+57) 1=false ∧ run x (64*n+57) 2=true := by
    rw [show 64*n+57=64*n+48+9 by omega]
    apply Center.reset (i:=0)
    intro i hi
    rw [past _ (by omega),level_high _ _ (by omega) (by omega)]
  rw [past t (Nat.le_refl _)]
  by_cases a : t%64=57
  · obtain ⟨n,rfl⟩ : ∃ n, t=64*n+57 := ⟨t/64,by omega⟩
    rw [(reset n (by omega)).1,Bool.or_false]
  by_cases d : t%64=59
  · obtain ⟨n,rfl⟩ : ∃ n, t=64*n+59 := ⟨t/64,by omega⟩
    have e := two_later x (64*n+57) (by rw [past _ (by omega),
      level_high _ _ (by omega) (by omega)]) (reset n (by omega))
    rw [show 64*n+59=64*n+57+2 by omega,e,Bool.or_false]
  rw [level_high b c a d];rfl

variable {x : Row} {b c : Train}

theorem Fits.west_at (h : Fits x b c) (t i : Nat) :
    run x t (-↑i)=west (level b c) i t := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    cases t with
    | zero => exact h i
    | succ t =>
      have earlier (k : Nat) (l : k≤t) : run x k 0=level b c k := ih k (by omega) 0
      cases i with
      | zero =>
        change (run x t (-1) ^^ (run x t 0 || run x t 1))=level b c (t+1)
        have e : run x t (-1)=west (level b c) 1 t := ih t (by omega) 1
        rw [boundary x b c t earlier,e,west,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      | succ i =>
        rw [run,step,localRule,show -↑(i+1:Nat)-1= -↑(i+2:Nat) by omega,
          show -↑(i+1:Nat)+1= -↑i by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega),
          west,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem Fits.emit (h : Fits x b c) (t : Nat) : run x t 0=level b c t :=
  h.west_at t 0

theorem level_drop (b c : Train) (n t : Nat) :
    level (drop b n) (drop c n) t=level b c (64*n+t) := by
  simp only [level,drop,show (64*n+t)%64=t%64 by omega,show (64*n+t)/64=n+t/64 by omega]

theorem west_drop (b c : Train) (n i t : Nat) :
    west (level (drop b n) (drop c n)) i t=west (level b c) i (64*n+t) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    match i with
    | 0 => exact level_drop b c n t
    | 1 => simp only [west,level_drop,Nat.add_assoc]
    | k+2 =>
      rw [west,west,ih _ (by omega),ih _ (by omega),ih _ (by omega),Nat.add_assoc]

theorem Fits.after (h : Fits x b c) (n : Nat) :
    Fits (run x (64*n)) (drop b n) (drop c n) := by
  intro i
  rw [h.west_at,west_drop,Nat.add_zero]

end Rule30.Double.Live
