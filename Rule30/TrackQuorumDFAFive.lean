import Rule30.TrackQuorumDFACode
import Rule30.TrackQuorumDFALimit

/-! The common 172-bit block at the unshifted origin settles the eventual
answer of every deterministic reader with at most five waiting states.
This also applies after any shared initialization before tick 412. -/
namespace Rule30.TrackQuorum.DFA.Five
open Scan
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def collect : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,v => v
  | n+1,t,x,v => collect n (t+1) (act x) (push 172 t x v)

theorem collectSound {t x v : Nat} (n : Nat)
    (r : RowAt (t+1) x) (a : History 172 t v) :
    History 172 (t+n) (collect n t x v) := by
  induction n generalizing t x v with
  | zero => exact a
  | succ n ih =>
    rw [collect,show t+(n+1)=t+1+n by omega]
    exact ih r.next (a.next r)

theorem transcript : History 172 584 record := by
  have c : collect 584 0 (act start) 0=record := by decide +kernel
  rw [←c]
  exact collectSound (t:=0) 584 origin.next (fun _ _ l => False.elim (by omega))

def Intro (f : Nat → Bool) :=
  ∀k,k<172 → (f (171-k)).toNat=(record >>> k)%2

theorem sampled {x : Row} (h : Shared x) :
    Intro (fun k => column x (412+k)) := by
  intro k l
  dsimp only
  rw [h _ (by omega),show 412+(171-k)+1=584-k by omega,
    ←transcript k l (by omega),Nat.testBit_to_div_mod,Nat.shiftRight_eq_div_pow]
  by_cases v : record / 2 ^ k % 2 = 1
  · rw [decide_eq_true v,Bool.toNat_true,v]
  rw [decide_eq_false v,Bool.toNat_false]
  omega

variable {α : Type} {M : Reader α} {pool : List α} {x y : Row}

theorem noWait (cap : Covers M pool) (l : pool.length≤5) {f : Nat → Bool}
    (a : Intro f) (q : α) (g : ∀i,i≤172 → Live M (state M q f i)) : False := by
  obtain ⟨p,m,u,w,t,b,c⟩ := compile cap l
  refine impossible m w (fun i => t (state M q f (172-i)))
    (fun i _ => b _ (g _ (by omega))) ?_
  intro k h
  dsimp only
  rw [←a k h,show 172-(k+1)=171-k by omega,show 172-k=171-k+1 by omega,state]
  exact c _ _ (g _ (by omega)) (g (171-k+1) (by omega))

theorem settle (cap : Covers M pool) (l : pool.length≤5) {f g : Nat → Bool}
    (a : Intro f) (b : Intro g) (q : α) :
    Accept M q f ↔ Accept M q g := by
  classical
  have h : Agree 172 f g := by
    intro i t
    have e := (a (171-i) (by omega)).trans (b (171-i) (by omega)).symm
    rw [show 171-(171-i)=i by omega] at e
    cases c : f i <;> cases d : g i <;> simp [c,d] at e ⊢
  exact ⟨fun u => Classical.byContradiction fun v => noWait cap l a q (waitingUntil h u v),
    fun v => Classical.byContradiction fun u =>
      noWait cap l b q (waitingUntil (fun i t => (h i t).symm) v u)⟩

theorem shifted (M : Reader α) (q : α) (f : Nat → Bool) (t i : Nat) :
    state M (state M q f t) (fun k => f (t+k)) i=state M q f (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,ih];rfl

theorem constantDecision (cap : Covers M pool) (bound : pool.length≤5)
    (a : Shared x) (b : Shared y) (q : α) :
    Accept M q (column x) ↔ Accept M q (column y) := by
  classical
  have h : Agree 584 (column x) (column y) :=
    fun i t => (a i (by omega)).trans (b i (by omega)).symm
  constructor
  · intro u
    apply Classical.byContradiction
    intro v
    apply noWait cap bound (sampled a) (state M q (column x) 412)
    intro i l
    rw [shifted]
    exact waitingUntil h u v _ (by omega)
  intro v
  apply Classical.byContradiction
  intro u
  apply noWait cap bound (sampled b) (state M q (column y) 412)
  intro i l
  rw [shifted]
  exact waitingUntil (T:=584) (fun j t => (h j t).symm) v u _ (by omega)

theorem noDistinction (cap : Covers M pool) (bound : pool.length≤5)
    (f : Two.CM.Table → Two.CM.State → Row) (h : ∀p s,Shared (f p s)) (q : α) :
    ¬∀p s,Accept M q (column (f p s)) ↔ Two.CM.Terminates p s := by
  intro c
  let p := Two.CM.example3
  have d := constantDecision cap bound (h p ⟨0,1,0⟩) (h p ⟨0,0,0⟩) q
  rw [c,c,Two.CM.example3_result,Two.CM.example3_result] at d
  omega

theorem noFixed (cap : Covers M pool) (bound : pool.length≤5) (q : α) :
    ¬∀p s,Accept M q (column (Track.Fixed.encoding.row
      (Track.Fixed.input (Two.CM.program p) (Two.CM.start p s)))) ↔ Two.CM.Terminates p s :=
  noDistinction cap bound _ (fun _ _ => ordinary _) q

theorem noTwin (cap : Covers M pool) (bound : pool.length≤5) (q : α) :
    ¬∀p s,Accept M q (column (Track.Twin.Fixed.row
      (Two.CM.program p) (Two.CM.start p s))) ↔ Two.CM.Terminates p s :=
  noDistinction cap bound _ (fun _ _ => doubled _ _) q

end Rule30.TrackQuorum.DFA.Five
