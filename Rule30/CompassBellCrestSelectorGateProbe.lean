import Rule30.CompassBellCrestSelectorGateCheck

namespace Rule30.HiddenTile.Difference.Gate
open Ruler (frame)
open Turn (Prefix Present grow)

def West (x : Row) := ∀i : Int,i≤ -32 → x i=decide (i%2=0)

def Outcome (x : Row) (t : Nat) (b : Bool) :=
  if b then ∃u, t≤u ∧ u<32 ∧ detector.fires (run x u)
  else ∀u, t≤u → ¬detector.fires (run x u)

variable {x : Row} {u : Prefix} {t n : Nat} {b : Bool}

theorem bit : ∀t : Fin 32,∀i : Fin 61,
    (alt t.val).testBit i.val=decide ((i.val+t.val)%2=0) := by decide +kernel

theorem fixed (w : West x) (p : Present x (-64) t u) (h : t<32) (g : lock t u=true) :
    ∀i : Int,i≤ -4 → run x t i=decide (i%2=0) := by
  rw [lock,decide_eq_true_eq] at g
  intro i hi
  by_cases l : i≤ -32
  · have q := persistent (x:=x) (a:= -32) (s:=0) (by decide) w t i l
    rwa [Nat.zero_add] at q
  let j := (i+64-↑t).toNat
  have jh : j<61-t := by unfold j;omega
  have q := p j (by omega)
  rw [frame,show (-64:Int)+↑j+↑t=i by unfold j;omega] at q
  have f := congrArg (fun v : Nat => v.testBit j) g.2
  simp only [Nat.testBit_mod_two_pow,decide_eq_true jh,Bool.true_and] at f
  rw [q,f]
  have z := bit ⟨t,h⟩ ⟨j,by omega⟩
  dsimp only at z
  rw [z]
  by_cases e : i%2=0
  · rw [decide_eq_true e,decide_eq_true (by unfold j;omega)]
  rw [decide_eq_false e,decide_eq_false (by unfold j;omega)]

theorem frozen (w : West x) (p : Present x (-64) t u) (h : t<32) (g : lock t u=true) :
    Outcome x t false := by
  intro s hs v
  have f := persistent (a:= -4) (by decide) (fixed w p h g) (s-t) (-5) (by decide)
  rw [Nat.add_sub_of_le hs] at f
  have q := v ⟨6,by decide⟩
  change run x s (-5)=true at q
  rw [q] at f
  contradiction

theorem test (p : Present x (-64) t u) (h : t<32) (g : 62-t≤u.1) :
    detector.fires (run x t) ↔ active t u=mark := by
  rw [fires]
  constructor
  · intro f
    have r := window p (by omega) (by omega) f
    rw [show ((-11:Int)-↑t-(-64)).toNat=53-t by omega] at r
    exact r
  intro f i hi
  rw [←f,active,show (512:Nat)=2^9 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight]
  rw [show (-11:Int)-↑t+↑i= -64+↑(53-t+i:Nat) by omega]
  exact p _ (by omega)

theorem probe_sound (w : West x) (p : Present x (-64) t u) (h : t+n=32)
    (g : probe b n t u=true) : Outcome x t b := by
  induction n generalizing t u with
  | zero => contradiction
  | succ n ih =>
    rw [probe,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at g
    rcases g with ⟨a,l⟩|⟨a,l⟩
    · rw [Bool.not_eq_true'] at a
      rw [a];exact frozen w p (by omega) l
    rw [decide_eq_true_eq] at a
    have f := test p (by omega) a
    split at l
    next r =>
      rw [l]
      exact ⟨t,by omega,by omega,f.mpr r⟩
    next r =>
      have z := ih p.next (by omega) l
      cases b with
      | true =>
        obtain ⟨v,e,k,m⟩ := z
        exact ⟨v,by omega,k,m⟩
      | false =>
        intro v e k
        by_cases q : t=v
        · subst v;exact r (f.mp k)
        exact z v (by omega) k

end Rule30.HiddenTile.Difference.Gate
