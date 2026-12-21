import Rule30.ComplexityWestEffect

/-!
On one orbit, prescribe one hold or flip for each of finitely many
different register pairs. The times may be chosen in advance relative
to a common starting tick. Any subset of the requests can instead
specify the stored values. Exactly one phase in a full cycle works.
-/
namespace Rule30.Complexity.West
open BlankCode
set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Stream := Nat → Nat → Bool

def Anti (F : Stream) (n : Nat) :=
  ∀i<n, ∀u, F i (u+2^i)=(!F i u)

variable {F : Stream} {n : Nat}

theorem unchanged (a : Anti F n) (m : Nat) (i u : Nat) (l : i<m) (e : i<n) :
    F i (u+2^m)=F i u := by
  induction m generalizing u with
  | zero => omega
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc]
    by_cases p : i=m
    · subst m
      rw [a i e,a i e,Bool.not_not]
    rw [ih _ (by omega),ih _ (by omega)]

def Fits (F : Stream) (n : Nat) (w : Nat → Bool) (q : Nat) := ∀i<n, F i q=w i

theorem realizes (a : Anti F n) (w : Nat → Bool) : ∃q<2^n, Fits F n w q := by
  induction n with
  | zero => exact ⟨0,by decide,fun i e => by omega⟩
  | succ n ih =>
    obtain ⟨q,l,f⟩ := ih (fun i e => a i (by omega))
    rw [Nat.pow_succ]
    by_cases r : F n q=w n
    · refine ⟨q,by omega,fun i e => ?_⟩
      by_cases b : i=n
      · rwa [b]
      exact f i (by omega)
    · refine ⟨q+2^n,by omega,fun i e => ?_⟩
      by_cases b : i=n
      · rw [b,a n (by omega)]
        revert r
        cases F n q <;> cases w n <;> decide
      rw [unchanged a n i q (by omega) e]
      exact f i (by omega)

theorem separates (a : Anti F n) (q r : Nat) (l : q<2^n) (m : r<2^n)
    (e : ∀i<n, F i q=F i r) : q=r := by
  induction n generalizing q r with
  | zero => simp only [Nat.pow_zero] at l m;omega
  | succ n ih =>
    rw [Nat.pow_succ] at l m
    have z := ih (fun i h => a i (by omega))
    have go (u v : Nat) (b : u<2^n) (c : v<2^n)
        (f : ∀i<n+1, F i u=F i (v+2^n)) : False := by
      have g : u=v := z u v b c (fun i h =>
        (f i (by omega)).trans (unchanged a n i v h (by omega)))
      have p := f n (by omega)
      rw [g,a n (by omega)] at p
      cases l : F n v <;> rw [l] at p <;> contradiction
    by_cases b : q<2^n <;> by_cases c : r<2^n
    · exact z q r b c (fun i l => e i (by omega))
    · exact False.elim (go q (r-2^n) b (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 2^n≤r)];exact e))
    · exact False.elim (go r (q-2^n) c (by omega)
        (by rw [Nat.sub_add_cancel (by omega : 2^n≤q)];exact fun i h => (e i h).symm))
    · have f : q-2^n=r-2^n := z _ _ (by omega) (by omega) (by
        intro i h
        have b' := unchanged a n i (q-2^n) h (by omega)
        have c' := unchanged a n i (r-2^n) h (by omega)
        rw [Nat.sub_add_cancel (by omega : 2^n≤q)] at b'
        rw [Nat.sub_add_cancel (by omega : 2^n≤r)] at c'
        exact b'.symm.trans ((e i (by omega)).trans c'))
      omega

def observe (x : Row) (r : Nat → Int) (h : Nat) (readBit : Nat → Bool)
    (offset : Nat → Nat) (u : Nat) : Stream := fun i q =>
  let d := u+h*q+offset i
  if readBit i then rim x d (r i)
  else rim x d (r (i+1)) ^^ rim x (d+h*2^i) (r (i+1))

variable {x : Row} {h : Nat} {r : Nat → Int}

def Bank (x : Row) (h : Nat) (r : Nat → Int) :=
  ∀i, Earlier x (h*2^i) (r i)

theorem together (p : Bank x h r) (n : Nat) :
    ∃t, ∀i≤n, Switch x (h*2^i) t (r i) := by
  induction n with
  | zero =>
    obtain ⟨t,s⟩ := p 0
    exact ⟨t,fun i l => by rwa [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨t,s⟩ := ih
    obtain ⟨v,b⟩ := p (n+1)
    refine ⟨t+v,fun i l => ?_⟩
    by_cases a : i=n+1
    · subst i
      exact ⟨fun _ g => b.past _ (by omega),fun _ g => b.changes _ (by omega)⟩
    have e := s i (by omega)
    exact ⟨fun _ g => e.past _ (by omega),fun _ g => e.changes _ (by omega)⟩

theorem opposite {t u : Nat} (s : ∀i≤n, Switch x (h*2^i) t (r i)) (l : t≤u)
    (readBit : Nat → Bool) (offset : Nat → Nat) :
    Anti (observe x r h readBit offset u) n := by
  intro i g q
  let d := u+h*q+offset i
  simp only [observe,Nat.mul_add,show u+(h*q+h*2^i)+offset i=d+h*2^i by unfold d;omega]
  split
  · exact (s i (by omega)).flip (by unfold d;omega)
  · have z := s (i+1) (by omega)
    rw [Nat.pow_succ,←Nat.mul_assoc] at z
    rw [show d+h*2^i+h*2^i=d+h*2^i*2 by omega,z.flip (by unfold d;omega)]
    cases rim x d (r (i+1)) <;> cases rim x (d+h*2^i) (r (i+1)) <;> rfl

theorem program (p : Bank x h r) (n : Nat) :
    ∃t, ∀u≥t, ∀(readBit : Nat → Bool) (offset : Nat → Nat) (w : Nat → Bool),
      let F := observe x r h readBit offset u
      ∃q<2^n, Fits F n w q ∧ ∀v<2^n, Fits F n w v → q=v := by
  obtain ⟨t,s⟩ := together p n
  refine ⟨t,fun u l a b w => ?_⟩
  have C := opposite s l a b
  obtain ⟨q,g,f⟩ := realizes C w
  exact ⟨q,g,f,fun v m d => separates C q v g m (fun i e => (f i e).trans (d i e).symm)⟩

end Rule30.Complexity.West
