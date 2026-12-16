import Rule30.CouplerDartMix

/-! A moving bit and its two possible local shields. While the next
two eastern sites are low, neither value transmits anything west.
The number of protected ticks need not be specified in advance. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition

namespace Ribbon

def one (e r b : Bool) := if e then r && !b else !r || b
def two (e r b : Bool) := if e then !r || b else r
def endSite (l : Int) (e : Bool) := l-2-↑e.toNat

def Held (x : Row) (l : Int) (e r b : Bool) :=
  x l=(!b) ∧ x (l-1)=one e r b ∧ x (l-2)=two e r b ∧ (e=true → x (l-3)=r)

def Clear (x : Row) (l : Int) := x (l+1)=false ∧ x (l+2)=false

variable {x y : Row} {l : Int} {e r b v : Bool}

theorem face (h : Held x l e r b) :
    x (endSite l e)=r ∧ x (endSite l e+1)=(!r || b) := by
  cases e
  · rw [show endSite l false=l-2 by simp [endSite],
      show l-2+1=l-1 by omega,h.2.2.1,h.2.1]
    exact ⟨rfl,rfl⟩
  rw [show endSite l true=l-3 by simp [endSite];omega,
    show l-3+1=l-2 by omega,h.2.2.2 rfl,h.2.2.1]
  exact ⟨rfl,rfl⟩

private theorem back (x : Row) (i : Int) :
    x (i-1)=(step x i ^^ (x i || x (i+1))) := by
  simp [step,localRule]

theorem advance (h : Held x l e r b) (g : Clear x l) :
    Held (step x) (l+1) e (!r) b := by
  have q : ∀ e r b : Bool,
      (one e r b ^^ !b)=one e (!r) b ∧
      (two e r b ^^ (one e r b || !b))=two e (!r) b ∧
      (r ^^ (two true r b || one true r b))=(!r) := by decide
  rw [Held,Int.add_sub_cancel,show l+1-2=l-1 by omega,show l+1-3=l-2 by omega,
    step,step,step,step,show l+1+1=l+2 by omega,show l-1-1=l-2 by omega,
    show l-2-1=l-3 by omega,show l-2+1=l-1 by omega,
    Int.add_sub_cancel,Int.sub_add_cancel,h.1,h.2.1,h.2.2.1,g.1,g.2]
  simp only [localRule,Bool.or_false,Bool.xor_false]
  refine ⟨True.intro,(q e r b).1,(q e r b).2.1,?_⟩
  intro t
  rw [h.2.2.2 t,t]
  exact (q e r b).2.2

theorem retreat (h : Held (step x) (l+1) e (!r) b) (g : Clear x l) :
    Held x l e r b := by
  have u : x l=(!b) := by
    have z := h.1
    rw [step,Int.add_sub_cancel,show l+1+1=l+2 by omega,g.1,g.2] at z
    simpa [localRule] using z
  have v : x (l-1)=one e r b := by
    have z := h.2.1
    rw [Int.add_sub_cancel] at z
    rw [back x l,z,u,g.1]
    cases e <;> cases r <;> cases b <;> decide
  have w : x (l-2)=two e r b := by
    have z := h.2.2.1
    rw [show l+1-2=l-1 by omega] at z
    rw [show l-2=l-1-1 by omega,back x (l-1),Int.sub_add_cancel,z,v,u]
    cases e <;> cases r <;> cases b <;> decide
  refine ⟨u,v,w,?_⟩
  intro p
  have z := h.2.2.2 p
  rw [show l+1-3=l-2 by omega] at z
  rw [show l-3=l-2-1 by omega,back x (l-2),show l-2+1=l-1 by omega,z,w,v,p]
  cases r <;> cases b <;> decide

def West (x y : Row) (d : Int) := ∀i≤d, x i=y i

theorem forward (h : Held x l e r b) (g : Held y l e r v)
    (p : West x y (endSite l e)) : West (step x) (step y) (endSite l e+1) := by
  let d := endSite l e
  intro i hi
  by_cases u : i=d+1
  · rw [u,step,step,Int.add_sub_cancel,p d (by omega)]
    have m (u : Row) (a : Bool) (f : Held u l e r a) : (u (d+1) || u (d+1+1))=true := by
      rw [(face f).2]
      cases e
      · have t : d+1+1=l := by simp [d,endSite];omega
        rw [t,f.1];cases r <;> cases a <;> decide
      have t : d+1+1=l-1 := by simp [d,endSite];omega
      rw [t,f.2.1];cases r <;> cases a <;> decide
    rw [localRule,localRule,m x b h,m y v g]
  by_cases u : i=d
  · rw [u,step,step,p _ (by omega),localRule,localRule,(face h).1,(face g).1,
      (face h).2,(face g).2]
    cases r <;> simp
  rw [step,step,p _ (by omega),p _ (by omega),p _ (by omega)]

theorem backward (h : Held x l e r b) (g : Held y l e r v)
    (p : West (step x) (step y) (endSite l e+1)) : West x y (endSite l e) := by
  let d := endSite l e
  have z (n : Nat) : x (d-↑n)=y (d-↑n) ∧ x (d-↑n-1)=y (d-↑n-1) := by
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero]
      refine ⟨(face h).1.trans (face g).1.symm,?_⟩
      rw [back x d,back y d,p d (by omega),(face h).1,(face g).1,(face h).2,(face g).2]
      cases r <;> simp
    | succ n ih =>
      rw [show d-↑(n+1:Nat)=d-↑n-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [back x (d-↑n-1),back y (d-↑n-1),Int.sub_add_cancel,
        p _ (by omega),ih.1,ih.2]
  intro i l
  have a := (z (d-i).toNat).1
  rwa [show d-↑(d-i).toNat=i by omega] at a

end Ribbon
end Rule30.Coupler.FixedPair
