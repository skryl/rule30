import Rule30.TrackFlagSlateDigits

/-! A report certified by the finite checker forces the entire
rectangle to encode genuine consecutive steps of the cyclic tag
system. Only the first row needs an external equality test. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
open TrackPairRead (rotate)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {s : State p} {w : Word} {x y n m : Nat}

theorem shift (s : State p) (w : Word) :
    (start s (body w%8)).left.val=body (if w.head?=some true then p.rules s.phase else []) := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b <;> simp [start,body,show (4+8*body w)%8=4 by omega,
      show (4+2+8*body w)%8=6 by omega]

theorem checked (s : State p) (l : w.length≤n) (u : y<radix n) :
    let c := CTS.next (p:=p) ⟨s.phase,w⟩
    (row n s (body w) y).phase=c.phase ∧
      (clean (row n s (body w) y) ↔ clean s ∧ y=body c.tape) := by
  have hi : body w/8=body w.tail := by
    cases w with
    | nil => rfl
    | cons b w => rw [body,List.tail_cons];cases b <;> simp <;> omega
  have g : w.tail.length≤n := by simp;omega
  dsimp only
  rw [row,phase,hi,digits _ _ _ _ g u,shift]
  have a : (start s (body w%8)).ok=true ↔ clean s := decide_eq_true_iff
  rw [a]
  cases w with
  | nil => simp [CTS.next,start,body]
  | cons b w =>
    rw [TrackPairRead.shift]
    have q : body (b::w)%8≠0 := by rw [body];cases b <;> simp <;> omega
    simp only [start,q,if_false,List.tail_cons,List.head?_cons,Option.some.injEq]
    cases b
    · simp [TrackPairRead.output,body]
    simp only [TrackPairRead.output,if_true,Queue.append,radix,Nat.pow_mul,show (2:Nat)^3=8 from rfl]
    simp

def rolls : Nat → Nat → State p → Nat → State p
  | 0,_,s,_ => s
  | m+1,n,s,x => rolls m n (row n s (x%radix n) (x/radix n%radix n)) (x/radix n)

theorem consistent {c : CTS.Config p}
    (a : s.phase=c.phase) (v : x%radix n=body c.tape)
    (h : clean (row n s (x%radix n) (x/radix n%radix n))) :
    clean s ∧ x/radix n%radix n=body (CTS.next c).tape ∧
      (row n s (x%radix n) (x/radix n%radix n)).phase=(CTS.next c).phase := by
  rcases c with ⟨i,w⟩
  change s.phase=i at a
  subst i
  have l : w.length≤n := fits.mp (v ▸ Nat.mod_lt x (room n))
  have q := checked s l (Nat.mod_lt (x/radix n) (room n))
  rw [v] at h ⊢
  obtain ⟨g,b⟩ := q.2.mp h
  exact ⟨g,b,q.1⟩

theorem prior (s : State p) (x n m : Nat) : clean (rolls m n s x) → clean s := by
  induction m generalizing s x with
  | zero => exact id
  | succ m ih =>
    rw [rolls]
    intro h
    have f := ih _ _ h
    rw [row] at f
    suffices ∀k (z : State p) (u v : Nat),clean (scan k z u v) → z.ok=true by
      exact of_decide_eq_true (this _ _ _ _ f)
    intro k
    induction k with
    | zero => exact fun _ _ _ b => b.1
    | succ k ik =>
      intro z u v d
      have q := ik _ _ _ d
      rw [take,Bool.and_eq_true] at q
      exact q.1

theorem sound {c : CTS.Config p} (a : s.phase=c.phase) (v : x%radix n=body c.tape)
    (l : x<radix n^m) (h : clean (rolls m n s x)) :
    CTS.halted (iterateSource CTS.next c m) := by
  induction m generalizing s x c with
  | zero =>
    rw [Nat.pow_zero] at l
    rw [show x=0 by omega,Nat.zero_mod] at v
    exact TrackPairRead.digit _ _ v.symm
  | succ m ih =>
    rw [rolls] at h
    have f := prior _ _ _ _ h
    obtain ⟨_,b,d⟩ := consistent a v f
    rw [iterateSource]
    exact ih d b ((Nat.div_lt_iff_lt_mul (room n)).mpr (by rwa [Nat.pow_succ] at l)) h

end Rule30.TrackFlag.Slate
