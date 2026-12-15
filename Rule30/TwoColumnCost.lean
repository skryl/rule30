import Rule30.TwoColumnSeam

/-!
The running time between the first h source intervals and the
origin is 13h plus at most thirteen ticks per table and starting
operand pair. No such estimate locates the very last active slot.
-/
namespace Rule30.Two.Column.Path
open Reach
open Ray (Label Table State)
open First.Resident (enabled)
variable {m : Nat}

private theorem union_count {α : Type} (u : List α) (n : Nat)
    (f : Nat → α → Bool) (g : α → Bool) (cost : Nat)
    (h : ∀ x∈u, g x=true → ∃ i<n, f i x=true)
    (v : ∀ i<n, (u.filter (f i)).length≤cost) :
    (u.filter g).length≤n*cost := by
  induction n generalizing g with
  | zero =>
    have z : u.filter g=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x w
      obtain ⟨k,l,_⟩ := h x (List.mem_filter.mp w).1 (List.mem_filter.mp w).2
      omega
    rw [z,List.length_nil];omega
  | succ n ih =>
    let a := fun x => g x && !(f n x)
    have y := ih a (by
      intro x e l
      obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp l
      obtain ⟨i,j,b⟩ := h x e p
      have z : i≠n := by intro k;subst i;rw [b] at q;contradiction
      exact ⟨i,by omega,b⟩) (fun _ e => v _ (by omega))
    have t (l : List α) :
        (l.filter g).length≤(l.filter a).length+(l.filter (f n)).length := by
      induction l with
      | nil => simp
      | cons b l r =>
        unfold a at *
        cases i : g b <;> cases j : f n b <;> simp [i,j] <;> omega
    rw [Nat.succ_mul]
    exact Nat.le_trans (t u) (Nat.add_le_add y (v n (by omega)))

theorem total (q : Label m) (b h : Nat) :
    ((First.through q h).filter (allowed q b)).length≤b*(b*Pool.choices m^(m+1)) := by
  let f (x y : Nat) := enabled (m:=m) ⟨q,x,y⟩ m q
  let g (x : Nat) (w : Paths.Path m) := (List.range b).any (fun y => f x y w)
  apply union_count _ _ g
  · intro w _ e
    obtain ⟨x,i,y,j,v⟩ := allowed_iff.mp e
    exact ⟨x,i,List.any_eq_true.mpr ⟨y,List.mem_range.mpr j,v⟩⟩
  intro x _
  apply union_count _ _ (f x)
  · intro w _ e
    obtain ⟨y,l,v⟩ := List.any_eq_true.mp e
    exact ⟨y,List.mem_range.mp l,v⟩
  exact fun y _ => First.Resident.batch_bound ⟨q,x,y⟩ h

theorem length (q : Label m) (b h : Nat) :
    count q b (h+1)=h+1+((First.through q h).filter (allowed q b)).length := by
  induction h with
  | zero =>
    rw [more,First.through,show count q b 0=0 by rfl,batch]
    omega
  | succ h ih =>
    rw [more,ih,First.through,List.filter_append,List.length_append,batch]
    omega

theorem cost (q : Label m) (b h : Nat) :
    13*(h+1)≤tick q b (h+1) ∧
    tick q b (h+1)≤13*(h+1+b*(b*Pool.choices m^(m+1))) ∧
    tick q b (h+1)≤13*(h+1+Pool.cap m h) := by
  have l := total q b h
  have g := Nat.le_trans (List.length_filter_le (allowed q b) (First.through q h))
    (First.quadratic q h)
  rw [tick,length]
  omega

theorem pins (p : Table m) (s : State m) (b h j : Nat) (l : j<(batch s.pc b h).length) :
    let r := trial p s (batch s.pc b h)[j]
    let t := 13*(count s.pc b h+j)
    let y := initial p s b
    run y (t+2) 0=r.a ∧ run y (t+4) 0=r.b ∧
    run y (t+6) 0=r.c ∧ run y (t+8) 0=r.d := by
  dsimp only [initial]
  rw [Column.read _ _ _ (by decide),Column.read _ _ _ (by decide),Column.read _ _ _ (by decide),
    Column.read _ _ _ (by decide),input,active _ _ _ _ l]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Two.Column.Path
