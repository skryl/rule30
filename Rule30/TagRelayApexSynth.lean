import Rule30.TagRelayApexSwap
import Rule30.TagRelayApexCommand

/-! A constructive permutation compiler using only the primary
stationary return with optional western spins. The first fifteen
phase assignments fix the sixteenth. Padding needs at most one
extra tick of the 86-tick western spin clock. -/

namespace Rule30.TagRelay.Apex.Synth
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

abbrev Table := Nibble → Nibble

private def label (n : Nat) : Nibble := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def place (f : Table) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let p := place f n
    p ++ exchange (action p (label n)) (f (label n))

private theorem swap_swap (a b i : Nibble) : swap a b (swap a b i)=i := by
  by_cases x : i=a
  · subst i
    by_cases h : b=a <;> simp [swap,h]
  by_cases y : i=b
  · subst i
    simp [swap,x]
  simp [swap,x,y]

private theorem onto (f : Table) (n : Nat) (j : Nibble) :
    ∃ i, action (place f n) i=j := by
  induction n generalizing j with
  | zero => exact ⟨j,rfl⟩
  | succ n ih =>
    obtain ⟨i,h⟩ := ih (swap (action (place f n) (label n)) (f (label n)) j)
    refine ⟨i,?_⟩
    simp only [place,action_append,exchange_correct,h,swap_swap]

private theorem fixed_at (f : Table) (h : ∀ i j, f i=f j → i=j)
    (n : Nat) (upper : n≤16) (i : Nibble) (l : i.val<n) :
    action (place f n) i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [place,action_append,exchange_correct]
    by_cases e : i=label n
    · subst i
      simp [swap]
    have a : i.val≠n := fun g => e (Fin.ext (g.trans (Nat.mod_eq_of_lt (by omega)).symm))
    have b := (not_congr (action_injective (place f n) i (label n))).mpr e
    have c : f i≠f (label n) := fun g => e (h _ _ g)
    rw [swap,if_neg b,ih (by omega) (by omega),if_neg c]

private theorem done_at (f : Table) (h : ∀ i j, f i=f j → i=j) (n : Nat) (eq : n=15) (j : Nibble) :
    action (place f n) j=f j := by
  by_cases a : j.val<n
  · exact fixed_at f h n (by omega) j a
  obtain ⟨i,b⟩ := onto f n (f j)
  have e : i=j := by
    by_cases c : i.val<n
    · rw [fixed_at f h n (by omega) i c] at b
      exact h _ _ b
    exact Fin.ext (by omega)
  rwa [e] at b

theorem placed (f : Table) (h : ∀ i j, f i=f j → i=j) (j : Nibble) :
    action (place f 15) j=f j := done_at f h 15 rfl j

theorem onto_of_injective (f : Table) (h : ∀ i j, f i=f j → i=j)
    (j : Nibble) : ∃ i, f i=j := by
  obtain ⟨i,b⟩ := onto f 15 j
  rw [placed f h] at b
  exact ⟨i,b⟩

private theorem sum_append (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,Nat.add_assoc]

theorem bounds (f : Table) (n : Nat) :
    (place f n).length=12*n ∧ (place f n).sum≤85*n := by
  induction n with
  | zero => simp [place]
  | succ n ih =>
    have q := exchange_spec (action (place f n) (label n)) (f (label n))
    simp only [place,List.length_append,sum_append]
    omega

private def small (r : Fin 8) : List Nat :=
  match r.val with
  | 0 => [0,2,1,5]
  | 1 => [1,1,3,6]
  | 2 => [1,3,2,8]
  | 3 => [1,1,2,5]
  | 4 => [0,5,0,7]
  | 5 => [0,1,7,7]
  | 6 => [0,0,1,1]
  | _ => [0,4,7,2]

private def pad (r : Fin 8) : List Nat :=
  let p := small r
  p++p++p++p++p++p

private theorem pad_spec : ∀ r : Fin 8, (pad r).length=24 ∧
    (pad r).sum≤90 ∧ (pad r).sum%16=2*r.val ∧
    ∀ i : Nibble, action (pad r) i=i := by decide +kernel

private def raiseSpin (m : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => (k+16*m)::ks

private theorem raised (m : Nat) (p : List Nat) (l : p.length=24) :
    (raiseSpin m p).length=24 ∧ (raiseSpin m p).sum=p.sum+16*m ∧
    ∀ i, action (raiseSpin m p) i=action p i := by
  cases p with
  | nil => contradiction
  | cons k ks =>
    refine ⟨l,by rw [raiseSpin,List.sum_cons,List.sum_cons];omega,?_⟩
    intro i
    have a : turn (k+16*m) i=turn k i := Fin.ext (by simp only [turn];omega)
    change action ks (turn (k+16*m) i)=action ks (turn k i)
    rw [a]

private def residue (s : Nat) : Fin 8 := ⟨s%16/2,by omega⟩

def fill (s : Nat) :=
  let p := pad (residue s)
  raiseSpin ((s-p.sum)/16) p

theorem fill_spec (s : Nat) (a : 90≤s) (b : s%2=0) :
    (fill s).length=24 ∧ (fill s).sum=s ∧ ∀ i,action (fill s) i=i := by
  obtain ⟨l,h,e,w⟩ := pad_spec (residue s)
  obtain ⟨q,t,u⟩ := raised ((s-(pad (residue s)).sum)/16) _ l
  refine ⟨q,?_,fun i => (u i).trans (w i)⟩
  change (raiseSpin _ _).sum=s
  rw [t]
  have : (residue s).val=s%16/2 := rfl
  omega

def parity (f : Table) := (place f 15).sum%2

def compile (f : Table) :=
  let p := place f 15
  p++fill (1366+parity f-p.sum)

private theorem enough (f : Table) :
    90≤1366+parity f-(place f 15).sum ∧ (1366+parity f-(place f 15).sum)%2=0 := by
  have h := (bounds f 15).2
  unfold parity
  omega

theorem correct (f : Table) (h : ∀ i j, f i=f j → i=j) (i : Nibble) :
    action (compile f) i=f i := by
  have a := enough f
  simp only [compile,action_append,(fill_spec _ a.1 a.2).2.2,placed f h]

theorem geometry (f : Table) : (compile f).length=204 ∧
    (compile f).sum=1366+parity f ∧ duration (compile f)=3522644+86*parity f := by
  have a := enough f
  have b := bounds f 15
  have c := fill_spec _ a.1 a.2
  rw [duration_eq]
  simp only [compile,List.length_append,sum_append]
  omega

theorem timing (f : Table) :
    duration (compile f)=3522644 ∨ duration (compile f)=3522730 := by
  rw [(geometry f).2.2]
  unfold parity
  omega

theorem send (f : Table) (h : ∀ i j, f i=f j → i=j) {x y : Row} {i : Nibble}
    (g : Ready x (Sequence.lay ((compile f).map command) y) i) :
    Ready (run x (3522644+86*parity f)) y (f i) := by
  have c := Sequence.perform g
  rwa [correct _ h,(geometry f).2.2] at c

end Rule30.TagRelay.Apex.Synth
