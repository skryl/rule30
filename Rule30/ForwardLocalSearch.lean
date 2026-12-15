import Rule30.ForwardLocalLocate
import Rule30.ForwardBounceRead

/-!
The first local signal stops one search. Count strobes modulo
seven only while the pair is moving right. All the extra ticks
spent moving left become part of the next contact's delay.
-/
namespace Rule30.ForwardLocal
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardBounce (Desk Search)
open ForwardTandem (Aligned Cursor Film)

def flow (h : Nat) (l : Bool) (x : Meter) : Nat → Meter
  | 0 => x
  | n+1 => advance h l (flow h l x n)

def beat (d h : Nat) (l : Bool) (x : Meter) := flow h l x (budget d 1)

inductive Pass (d h : Nat) (l : Bool) : Meter → Nat → Meter → Prop
  | stop {x} : signal h l (beat d h l x) → Pass d h l x 1 (beat d h l x)
  | more {x y n} : ¬signal h l (beat d h l x) →
      Pass d h l (beat d h l x) n y → Pass d h l x (n+1) y

def probe (d : Nat) : Search := fun a b r =>
  ∃ h x l n y, Locate a.lag a.scene h x l ∧ Pass d h l ⟨x,0⟩ n y ∧
    b=⟨a.time+n,y.scene,h⟩ ∧ r=n%7

variable {d h i j n m : Nat} {l : Bool} {x y z : Meter} {u : Row} {a b c : Desk}

theorem Pass.unique (f : Pass d h l x i y) (g : Pass d h l x j z) : i=j ∧ y=z := by
  induction f generalizing j z with
  | stop f =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | more k _ => exact False.elim (k f)
  | more f _ ih =>
    cases g with
    | stop k => exact False.elim (f k)
    | more _ g =>
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem probe_unique (f : probe d a b i) (g : probe d a c j) : b=c ∧ i=j := by
  obtain ⟨_,_,_,_,_,p,f,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,_,q,g,rfl,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := p.unique q
  obtain ⟨rfl,rfl⟩ := f.unique g
  exact ⟨rfl,rfl⟩

theorem accrue (h : Nat) (l : Bool) (u : Row) (m n : Nat) :
    flow h l (sample h l u m) n=sample h l u (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flow,ih,Nat.add_succ,sample]

theorem addBeat (d h : Nat) (l : Bool) (u : Row) (i : Nat) :
    beat d h l (sample h l u (budget d i))=sample h l u (budget d (i+1)) := by
  rw [beat,accrue,ForwardDuet.times]

private theorem reach (q : m<n) (f : signal h l (sample h l u (budget d n)))
    (a : ∀ i, m<i → i<n → ¬signal h l (sample h l u (budget d i))) :
    Pass d h l (sample h l u (budget d m)) (n-m) (sample h l u (budget d n)) := by
  induction e : n-m generalizing m with
  | zero => omega
  | succ t ih =>
    by_cases k : n=m+1
    · subst n
      rw [show t=0 by omega,←addBeat]
      apply Pass.stop
      rw [addBeat]
      exact f
    apply Pass.more
    · rw [addBeat]
      exact a _ (by omega) (by omega)
    rw [addBeat]
    exact ih (m:=m+1) (by omega) (fun i r => a i (by omega)) (by omega)

theorem search {p : Program} {L : Film} {t s : Nat} {r : Int}
    (f : Aligned p L ⟨t,r⟩ s) (u : n≤lag ⟨t,r⟩) (e : s=2^j*(2*m+1)) :
    let c : Cursor := ⟨t,r⟩
    probe (data p).length
      ⟨t,ForwardDelay.view (L t) n (ForwardPulse.rail (-2) n),n⟩
      ⟨t+2^j,frame (contact L c) (budget (data p).length (2^j)),lag c⟩ (2^j%7) := by
  have g := reach (Nat.two_pow_pos j) ((test f _).mpr (f.new e))
    (fun i a b v => by
      have k := (test f i).mp v
      rw [f.before e i a b] at k;contradiction)
  simp only [budget,Nat.mul_zero,sample,Nat.sub_zero] at g
  exact ⟨_,_,_,_,_,located f u,g,by simp only [scene,budget],rfl⟩

end Rule30.ForwardLocal
