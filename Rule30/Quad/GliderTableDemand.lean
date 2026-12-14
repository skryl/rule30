import Rule30.Quad.GliderTableMask

/-! A 46-tick boundary trace and repeated preimage checks. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed
open Center.Masks (full)
open Frontier (Reach)

def line (r : Nat) := (0x6cc399999999b30e6666666 >>> (2*(r%46))) &&& 3

def Stable (x : Row) (j : Int) (p t : Nat) :=
  ∀ s<t, Has (frame x s) j 2 (line (p+s))

variable {x : Row} {j : Int} {p d n a m b t r w : Nat}

theorem Stable.append (h : Stable x j p t) (a : Stable (frame x t) j (p+t) r) :
    Stable x j p (t+r) := by
  intro s hs
  by_cases lt : s<t
  · exact h _ lt
  rw [show s=t+(s-t) by omega,add,←Nat.add_assoc]
  exact a _ (by omega)

def need (m b d : Nat) (p n a w : Nat) : Nat → Nat
  | 0 => if m≤n ∧ agree m a b then full d else 0
  | t+1 =>
    let c := w &&& 15
    if agree 2 a (line p) then
      back d n a c (need m b d (p+1) (n-2+c) (update 1 a) (w >>> 4) t)
    else 0

theorem satisfy (h : Reach x j d n a (need m b d p n a w t)) :
    Stable x j p t ∧ Has (frame x t) j m b := by
  induction t generalizing x p n a w with
  | zero =>
    rw [need] at h
    split at h
    next ok =>
      rw [origin]
      exact ⟨fun _ lt => by omega,h.known.replace ok.1 ok.2⟩
    have bad := h.extra
    simp at bad
  | succ t ih =>
    rw [need] at h
    split at h
    next ok =>
      obtain ⟨lo,e⟩ := advance h
      obtain ⟨z,f⟩ := ih e
      have head : Stable x j p 1 := by
        intro i hi
        rw [show i=0 by omega,origin,Nat.add_zero]
        exact h.known.replace lo ok
      rw [show t+1=1+t by omega,add]
      exact ⟨head.append z,f⟩
    have bad := h.extra
    simp at bad

theorem checked (h : Has x j n a) (ok : need m b d p n a w t=full d) :
    Stable x j p t ∧ Has (frame x t) j m b :=
  satisfy (n:=n) (d:=d) (a:=a) (w:=w) (by rw [ok];exact Frontier.begin d h)

end Rule30.Quad.Glider.Table
