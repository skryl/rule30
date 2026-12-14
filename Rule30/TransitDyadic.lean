import Rule30.TransitDegree
import Rule30.TransitRectangle

/-!
Every finite-support word in the moving right frame returns on a
common dyadic clock. An extra unit of slack in the degree bound buys
two more input bits for one extra clock bit. After a single-bit
extension the slack can be reset to nearly the previous period.
-/
namespace Rule30.Transit.Time

def line (x : X) (i : Nat) : Line := fun t => (steps x t).val i
def Short (x : X) (n : Nat) := ∀ i, n ≤ i → x.val i = false

theorem tick (x : X) (i : Nat) :
    change (line x i) = join (line x (i+1)) (line x (i+2)) := by
  funext t
  let a := (steps x t).val i
  let b := (steps x t).val (i+1)
  let c := (steps x t).val (i+2)
  change ((a ^^ (b || c)) ^^ a) = (b || c)
  cases a <;> cases b <;> cases c <;> rfl

theorem child (x : X) (i : Nat) : line (tail x) i = line x (i+1) := by
  funext t
  have h : tail (steps x t) = steps (tail x) t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg Transit.next ih
  unfold line
  rw [← h];rfl

theorem Short.tail {x : X} {n : Nat} (s : Short x (n+1)) : Short (tail x) n :=
  fun _ hi => s _ (by omega)

theorem Short.drop {x : X} {n : Nat} (s : Short x n) (j : Nat) : Short (drop j x) n :=
  fun _ hi => s _ (by omega)

/-- The leading column has degree strictly below 2^h minus r.
The next column has degree strictly below 2^h. -/
def Plan (n h r : Nat) :=
  ∀ x : X, Short x n → ∃ a b, a+r < 2^h ∧ b < 2^h ∧
    Degree (line x 0) a ∧ Degree (line x 1) b

theorem start : Plan 0 0 0 := by
  intro x s
  have h : steps x 1 = x := support_period x 0 s
  have d (i : Nat) : Degree (line x i) 0 := by
    intro t
    change ((steps x (t+1)).val i ^^ (steps x t).val i) = false
    rw [Nat.add_comm,steps_add,h,Bool.xor_self]
  exact ⟨0,0,by decide,by decide,d _,d _⟩

namespace Plan
variable {n h r : Nat}

theorem cap (p : Plan n h r) {x : X} (s : Short x (n+1)) :
    Degree (line x 0) (2^h) ∧
      ∃ a, a+r < 2^h ∧ Degree (line x 1) a := by
  obtain ⟨a,b,lt,le,u,v⟩ := p _ s.tail
  rw [child] at u v
  have w := ((u.period (h:=h) (by omega)).or (v.period le)).cap
  rw [← tick x 0] at w
  have hp : 0 < 2^h := Nat.pow_pos (by decide)
  have z := w.up
  rw [show 2^h-1+1=2^h by omega] at z
  exact ⟨z,a,lt,u⟩

theorem reset (p : Plan n h r) : Plan (n+1) (h+1) (2^h-1) := by
  intro x s
  obtain ⟨u,a,lt,v⟩ := p.cap s
  rw [Nat.pow_succ]
  exact ⟨_,_,by omega,by omega,u,v⟩

theorem pair (p : Plan n h (r+1)) : Plan (n+2) (h+1) r := by
  intro x s
  obtain ⟨u,a,lt,v⟩ := p.cap s.tail
  rw [child] at u v
  have w := u.or v
  rw [← tick x 0] at w
  rw [Nat.pow_succ]
  exact ⟨_,_,by omega,by omega,w.up,u⟩

theorem pairs (j : Nat) (p : Plan n h (r+j)) : Plan (n+2*j) (h+j) r := by
  induction j generalizing n h with
  | zero => simpa using p
  | succ j ih =>
    rw [← Nat.add_assoc] at p
    have q := ih p.pair
    rwa [show n+2+2*j=n+2*(j+1) by omega,show h+1+j=h+(j+1) by omega] at q

theorem shrink {m : Nat} (p : Plan n h r) (le : m ≤ n) : Plan m h r :=
  fun x s => p x (fun i hi => s i (by omega))

theorem period (p : Plan n h r) {x : X} (s : Short x n) :
    steps x (2^h) = x := by
  apply Subtype.ext
  funext i
  obtain ⟨_,_,lt,_,w,_⟩ := p _ (s.drop i)
  have q := w.period (h:=h) (by omega) 0
  unfold line at q
  rw [Nat.zero_add,← drop_steps] at q
  simpa only [steps,drop,Nat.add_zero] using q

theorem stretch (p : Plan n h r) {m : Nat} (lo : n ≤ m) (hi : m < n+2*2^h) :
    ∃ q s, Plan m q s ∧ 2*q ≤ m-n+2*h+2 := by
  let j := (m-n)/2
  have le : j ≤ 2^h-1 := by unfold j;omega
  have u : Plan (n+1) (h+1) (2^h-1-j+j) :=
    (Nat.sub_add_cancel le).symm ▸ p.reset
  exact ⟨_,_,(u.pairs j).shrink (by unfold j;omega),by unfold j;omega⟩

end Plan

theorem budget (h : Nat) : ∃ r, Plan h h r := by
  induction h with
  | zero => exact ⟨0,start⟩
  | succ h ih => obtain ⟨r,p⟩ := ih;exact ⟨_,p.reset⟩

theorem logarithmic {n : Nat} (p : 0 < n) :
    ∃ q r, Plan n q r ∧ 2*q ≤ n + n.log2 + 2 := by
  obtain ⟨r,b⟩ := budget n.log2
  have lo : n.log2 ≤ n := Nat.log2_le_self _
  have hi : n < 2^(n.log2+1) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega)
  rw [Nat.pow_succ] at hi
  obtain ⟨q,s,a,lt⟩ := b.stretch (m:=n) lo (by omega)
  exact ⟨_,_,a,by omega⟩

theorem level : Plan 19 11 0 := by
  have p : Plan 2 2 (0+1) := start.reset.reset
  have q : Plan 5 4 (0+7) := p.pair.reset
  exact q.pairs 7

theorem tower : Plan 4114 2059 0 := by
  have p : Plan 20 12 (0+2047) := level.reset
  exact p.pairs 2047

theorem practical {n : Nat} (lo : 19 ≤ n) (hi : n ≤ 4114) :
    ∃ q r, Plan n q r ∧ 2*q ≤ n+5 := by
  obtain ⟨q,s,a,lt⟩ := level.stretch (m:=n) lo (by omega)
  exact ⟨_,_,a,by omega⟩

/-- The successive length limits are 0, 1, 4, 19, 4114, ...
The next limit is more than 2^2060. -/
def ladder : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let a := ladder j
    (a.1+1+2*(2^a.2-1), a.2+1+(2^a.2-1))

theorem rung (j : Nat) :
    Plan (ladder j).1 (ladder j).2 0 ∧ 2*(ladder j).2 = (ladder j).1+j := by
  induction j with
  | zero => exact ⟨start,rfl⟩
  | succ j ih =>
    have r := ih.1.reset
    have p : Plan ((ladder j).1+1) ((ladder j).2+1) (0+(2^(ladder j).2-1)) := by
      rw [Nat.zero_add];exact r
    exact ⟨p.pairs _,by simp only [ladder];omega⟩

theorem interval (j n : Nat) (a : (ladder j).1 ≤ n) (b : n ≤ (ladder (j+1)).1) :
    ∃ q r, Plan n q r ∧ 2*q ≤ n + j + 2 := by
  have p := Nat.pow_pos (n:=(ladder j).2) (a:=2) (by decide)
  have z := rung j
  rw [ladder] at b
  dsimp only at b
  obtain ⟨q,r,u,e⟩ := z.1.stretch (m:=n) a (by omega)
  exact ⟨q,r,u,by omega⟩

end Rule30.Transit.Time
