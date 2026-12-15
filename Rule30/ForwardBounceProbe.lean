import Rule30.ForwardBounceRead
import Rule30.ForwardDuet

/-!
A synchronous search. Each strobe makes exactly P ordinary steps
of the pair and advances a seven-state phase. The index of Pass
records the length of the execution only. At no point does the
controller inspect that length.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (budget data)
open CTS (Program)
open ForwardPulse (Sensor during)
open ForwardDuet (drive signal test Seat)
open ForwardTandem (Aligned Cursor Film)

structure Probe where
  pair : Sensor
  phase : Fin 7

def tick (d : Nat) (p : Probe) : Probe :=
  ⟨during p.pair (budget d 1),⟨(p.phase.val+1)%7,Nat.mod_lt _ (by decide)⟩⟩

def fromStart (d : Nat) (x : Row) (k : Nat) : Probe :=
  ⟨drive d x k,⟨k%7,Nat.mod_lt _ (by decide)⟩⟩

inductive Pass (d : Nat) : Probe → Nat → Probe → Prop
  | stop {p} : signal d (tick d p).pair → Pass d p 1 (tick d p)
  | more {p n q} : ¬signal d (tick d p).pair →
      Pass d (tick d p) n q → Pass d p (n+1) q

def chase (d : Nat) : Search := fun a b k =>
  ∃ n p, Pass d (fromStart d a.scene 0) n p ∧ b=⟨a.time+n,p.pair.scene,a.lag⟩ ∧ k=p.phase.val

variable {d i j n m : Nat} {p q r : Probe} {x : Row} {a b c : Desk}

theorem Pass.unique (f : Pass d p i q) (g : Pass d p j r) : i=j ∧ q=r := by
  induction f generalizing j r with
  | stop f =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | more h _ => exact False.elim (h f)
  | more f _ ih =>
    cases g with
    | stop h => exact False.elim (f h)
    | more _ g =>
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem chase_unique (f : chase d a b i) (g : chase d a c j) : b=c ∧ i=j := by
  obtain ⟨_,_,f,rfl,rfl⟩ := f
  obtain ⟨_,_,g,rfl,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := f.unique g
  exact ⟨rfl,rfl⟩

theorem strobe (d : Nat) (x : Row) (n : Nat) :
    tick d (fromStart d x n)=fromStart d x (n+1) := by
  simp only [tick,fromStart,drive,ForwardDuet.times,ForwardDuet.combine]
  congr 1
  exact Fin.ext (by simp [Nat.mod_add_mod])

private theorem arrive (h : m<n) (u : signal d (drive d x n))
    (a : ∀ k, m<k → k<n → ¬signal d (drive d x k)) :
    Pass d (fromStart d x m) (n-m) (fromStart d x n) := by
  induction eq : n-m generalizing m with
  | zero => omega
  | succ t ih =>
    by_cases e : n=m+1
    · subst n
      rw [show t=0 by omega,←strobe]
      apply Pass.stop
      rw [strobe]
      exact u
    apply Pass.more
    · rw [strobe]
      exact a _ (by omega) (by omega)
    rw [strobe]
    exact ih (m:=m+1) (by omega) (fun k r => a k (by omega)) (by omega)

theorem search {P : Program} {L : Film} {t s lag : Nat} {r : Int}
    (f : Aligned P L ⟨t,r⟩ s) (g : Seat L ⟨t,r⟩ x) (z : s=2^j*(2*m+1)) :
    chase (data P).length ⟨t,x,lag⟩
      ⟨t+2^j,(drive (data P).length x (2^j)).scene,lag⟩ (2^j%7) := by
  refine ⟨2^j,fromStart _ _ (2^j),?_,rfl,rfl⟩
  have k := arrive (Nat.two_pow_pos j) ((test f g _).mpr (f.new z))
    (fun i h l a => by
      have q := (test f g i).mp a
      rw [f.before z i h l] at q
      contradiction)
  exact k

end Rule30.ForwardBounce
