import Rule30.RawCounter
import Rule30.PeriodicChannel

/-!
The stream of controls at digit n encodes the entire lower n-bit
state. Any two different lower states force a later physical write
with equal previous targets and unequal new targets, within two periods.
-/
namespace Rule30.RawCounter
open Counter Carrier

variable {n s t : Nat}

theorem periodic (h : ready n ≤ s) : source n (s+2^n) = source n s :=
  ((clock n).prior.later h) _ (by omega)

theorem residue (h : ready n ≤ s) (a : Nat) : source n (s+a) = source n (s+a%2^n) := by
  have p := ((clock n).prior.later (show ready n ≤ s+a%2^n by omega)).times (a/2^n)
  rw [Clock.Returns, Nat.add_assoc, Nat.mod_add_div] at p
  exact p _ (by omega)

def trace (n s : Nat) := fun i : Fin (2^n) => source n (s+i.val)

def recover (u : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | 1,t => u t
  | d+2,t => recover u d (t+1) ^^ (recover u (d+1) t || recover u d t)

def input (n : Nat) (z : Fin (2^n) → Bool) (i : Nat) :=
  z ⟨i%2^n,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def decode (n : Nat) (z : Fin (2^n) → Bool) :=
  List.ofFn fun i : Fin n => recover (input n z) (tap n-1-tap i.val) 0

/-- Reconstruct the diagonals on the left using consecutive readings
of the physical source and the known zero guard. -/
theorem back (h : ready n ≤ s) (d t : Nat) :
    recover (input n (trace n s)) d t =
      ray one (s+t) (↑(tap n)-1-↑d) := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    match d with
    | 0 =>
      rw [recover,Int.natCast_zero,Int.sub_zero]
      exact ((clock n).guard (show ready n ≤ s+t by omega)).symm
    | 1 =>
      rw [recover,show (↑(tap n):Int)-1-↑(1:Nat)=↑(tap n)-2 by omega]
      exact (residue h t).symm
    | d+2 =>
      let j := (↑(tap n):Int)-1-↑d
      rw [recover,ih _ (by omega),ih _ (by omega),ih _ (by omega),
        ← Nat.add_assoc,advance,localRule,
        show (↑(tap n):Int)-1-↑(d+1)=j-1 by unfold j;omega,
        show (↑(tap n):Int)-1-↑(d+2)=j-2 by unfold j;omega]
      exact (show ∀ a b : Bool, ((a ^^ b) ^^ b) = a by decide) _ _

theorem decode_ok (h : ready n ≤ s) : decode n (trace n s) = snapshot s n := by
  apply List.ext_getElem
  · simp [decode]
  intro i hi hi'
  have lt := increasing (show i<n by simpa using hi')
  simp only [decode,snapshot,List.getElem_ofFn,read_eq,back h,Nat.add_zero]
  congr 1
  omega

theorem different (hs : ready n ≤ s) (ht : ready n ≤ t)
    (p : snapshot s n ≠ snapshot t n) :
    ∃ d < 2^n, source n (s+d) ≠ source n (t+d) := by
  have ne : trace n s ≠ trace n t := by
    intro eq
    exact p (by rw [← decode_ok hs,← decode_ok ht,eq])
  simp only [ne_eq,funext_iff,Classical.not_forall] at ne
  obtain ⟨i,hi⟩ := ne
  exact ⟨_,i.isLt,hi⟩

private theorem first {f g : Nat → Bool} {d : Nat} (h : f d ≠ g d) :
    ∃ k ≤ d, f k ≠ g k ∧ ∀ i < k, f i = g i := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases eq : ∀ i < d, f i = g i
    · exact ⟨d,Nat.le_refl _,h,eq⟩
    simp only [Classical.not_forall,Classical.not_imp] at eq
    obtain ⟨i,lt,p⟩ := eq
    obtain ⟨j,le,r⟩ := ih i lt p
    exact ⟨j,by omega,r⟩

def Changed (n s t d : Nat) :=
  source n (s+d) ≠ source n (t+d) ∧
  target n (s+d) = target n (t+d) ∧
  target n (s+d+1) ≠ target n (t+d+1)

private theorem action (hs : ready n ≤ s) (ht : ready n ≤ t) (d : Nat)
    (p : source n (s+d) ≠ source n (t+d)) :
    ∃ k ≤ d, source n (s+k) ≠ source n (t+k) ∧
      (target n (s+k) = target n (t+k) ↔ target n s = target n t) ∧
      (target n (s+k+1) ≠ target n (t+k+1) ↔ target n s = target n t) := by
  obtain ⟨k,le,ne,low⟩ := first (f:=fun i => source n (s+i))
    (g:=fun i => source n (t+i)) (d:=d) p
  have before (j : Nat) (hj : j ≤ k) :
      target n (s+j) = target n (t+j) ↔ target n s = target n t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc t,next _ _ (by omega),next _ _ (by omega),
        low j (by omega),Bool.xor_left_inj,ih (by omega)]
  refine ⟨k,le,ne,before k (Nat.le_refl _),?_⟩
  rw [next _ _ (by omega),next _ _ (by omega),← before k (Nat.le_refl _)]
  exact (show ∀ a b c d : Bool, c ≠ d → ((a ^^ c) ≠ (b ^^ d) ↔ a=b) by decide) _ _ _ _ ne

theorem responds (hs : ready n ≤ s) (ht : ready n ≤ t)
    (p : snapshot s n ≠ snapshot t n) :
    ∃ d < 2*2^n, Changed n s t d := by
  obtain ⟨d,lt,ne⟩ := different hs ht p
  obtain ⟨k,le,z,b,a⟩ := action hs ht d ne
  by_cases eq : target n s = target n t
  · exact ⟨k,by omega,z,b.mpr eq,a.mpr eq⟩
  have same : target n (s+k+1) = target n (t+k+1) := by
    exact Classical.byContradiction (fun bad => eq (a.mp bad))
  have r : source n (s+k+1+(2^n-1)) ≠ source n (t+k+1+(2^n-1)) := by
    rw [show s+k+1+(2^n-1)=s+k+2^n by omega,show t+k+1+(2^n-1)=t+k+2^n by omega,
      periodic (by omega),periodic (by omega)]
    exact z
  obtain ⟨i,hi,si,bi,ai⟩ := action (s:=s+k+1) (t:=t+k+1) (n:=n)
    (by omega) (by omega) (2^n-1) r
  refine ⟨k+1+i,by omega,?_⟩
  rw [Changed,show s+(k+1+i)=s+k+1+i by omega,show t+(k+1+i)=t+k+1+i by omega]
  exact ⟨si,bi.mpr same,ai.mpr same⟩


private theorem earlier {x y : Row} (j : Int) (d : Nat)
    (ok : ∀ t ≤ d, ray x t (j+d) = ray y t (j+d) ∧
      ray x t (j+d+1) = ray y t (j+d+1)) : x j = y j := by
  induction d with
  | zero => simpa [ray,run] using (ok 0 (by omega)).1
  | succ d ih =>
    apply ih
    intro t ht
    have z := (ok (t+1) (by omega)).2
    have q := ok t (by omega)
    rw [advance,advance,localRule,localRule,Int.add_sub_cancel,q.1,q.2,
      Bool.xor_left_inj] at z
    rw [show j+↑(d+1)+1-2=j+↑d by omega] at z
    rw [show j+↑d+1=j+↑(d+1) by omega]
    exact ⟨z,q.1⟩

/-- At a settled tap change just the one physical site. Earlier
diagonals still agree and this one stays opposite. -/
theorem flip_digit (h : ready n ≤ s) (t : Nat) :
    let x := ray one s
    let y := Channel.flipAt x (tap n)
    ray x t (tap n) ≠ ray y t (tap n) := by
  let x := ray one s
  let y := Channel.flipAt x (tap n)
  have a : Agree (↑(tap n)-1) y x := by
    intro j hj
    simp [y,Channel.flipAt,show j ≠ ↑(tap n) by omega]
  change ray x t (tap n) ≠ ray y t (tap n)
  induction t with
  | zero => simp [ray,run,y,Channel.flipAt]
  | succ t ih =>
    have guard : ray x t (↑(tap n)-1) = false := by
      unfold x
      rw [← Carrier.add]
      exact (clock n).guard (show ready n ≤ s+t by omega)
    rw [advance,advance,localRule,localRule,a.after _ _ (by omega),a.after _ _ (by omega),
      guard,Bool.false_or,Bool.false_or,ne_eq,Bool.xor_right_inj]
    exact ih

/-- Both neighbors together determine the preceding diagonal. At every
distance d beyond the edited tap, the pair must contain a changed
physical write in each block of d+1 ticks. The edited row need not be
a valid counter code. -/
theorem reaches (h : ready n ≤ s) (d u : Nat) :
    let x := ray one s
    let y := Channel.flipAt x (tap n)
    let j := (tap n:Int)+↑d
    ∃ a ≤ d, ray x (u+a) j ≠ ray y (u+a) j ∨
      ray x (u+a) (j+1) ≠ ray y (u+a) (j+1) := by
  let x := ray one s
  let y := Channel.flipAt x (tap n)
  dsimp only
  apply Classical.byContradiction
  intro bad
  apply flip_digit h u
  apply earlier (x:=ray x u) (y:=ray y u) (tap n) d
  intro t ht
  rw [← Carrier.add x u t,← Carrier.add y u t]
  constructor
  · exact Classical.byContradiction (fun ne => bad ⟨t,ht,.inl ne⟩)
  · exact Classical.byContradiction (fun ne => bad ⟨t,ht,.inr ne⟩)

end Rule30.RawCounter
