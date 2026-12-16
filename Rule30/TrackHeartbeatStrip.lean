import Rule30.Cascade
import Rule30.CenterGap
import Rule30.Ruler

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! When the two boundaries of a strip repeat, a repeated
interior at the same phase fixes the strip's whole future. -/

def Beat (x : Row) (a : Int) (p T : Nat) :=
  ∀ t,T≤t → run x (t+p) a=run x t a

def Match (x : Row) (u v : Nat) (i : Int) :=
  ∀ t,run x (u+t) i=run x (v+t) i

variable {x : Row} {p T u v : Nat} {a b : Int}

theorem Beat.repeat (h : Beat x a p T) (i t : Nat) :
    run x (T+p*i+t) a=run x (T+t) a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,show T+(p*i+p)+t=T+p*i+t+p by omega,h _ (by omega),ih]

theorem Beat.lock (h : Beat x a p T) (i j : Nat) :
    Match x (T+p*i) (T+p*j) a :=
  fun t => (h.repeat i t).trans (h.repeat j t).symm

theorem between (l : Match x u v a) (r : Match x u v b)
    (f : ∀i,a<i → i<b → run x u i=run x v i) :
    ∀i,a≤i → i≤b → Match x u v i := by
  intro i p q t
  induction t generalizing i with
  | zero =>
    by_cases g : i=a
    · subst i;exact l 0
    by_cases h : i=b
    · subst i;exact r 0
    exact f i (by omega) (by omega)
  | succ t ih =>
    by_cases g : i=a
    · subst i;exact l (t+1)
    by_cases h : i=b
    · subst i;exact r (t+1)
    rw [←Nat.add_assoc,←Nat.add_assoc v,run,run,step,step,ih _ (by omega) (by omega),
      ih i p q,ih _ (by omega) (by omega)]

theorem Match.west (l : Match x u v a) (r : Match x u v (a+1)) :
    Match x u v (a-1) := by
  intro t
  have e := l (t+1)
  rw [←Nat.add_assoc,←Nat.add_assoc v,run,run,step,step,l t,r t,localRule,localRule] at e
  exact (show ∀ i j k : Bool, (i ^^ k)=(j ^^ k) → i=j by decide) _ _ _ e

theorem half (l : a<b) (g : ∀i,a≤i → i≤b → Match x u v i) :
    ∀i,i≤b → Match x u v i := by
  have f (n : Nat) : ∀i,a-↑n≤i → i≤b → Match x u v i := by
    induction n with
    | zero => simpa using g
    | succ n ih =>
      intro i p q
      by_cases h : a-↑n≤i
      · exact ih i h q
      rw [show i=a-↑n-1 by omega]
      exact (ih _ (by omega) (by omega)).west (ih _ (by omega) (by omega))
  exact fun i p => f (a-i).toNat i (by omega) p

end Rule30.TrackHeartbeat
