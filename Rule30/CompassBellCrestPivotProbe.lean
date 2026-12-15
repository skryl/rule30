import Rule30.CompassBellCrestPivotEarly

namespace Rule30.HiddenTile.Difference.Pivot
open Ruler (frame)
open Turn (Prefix Present grow)

def West (x : Row) := ∀i : Int,i≤ -32 → x i=decide (i%2=0)

def Outcome (x : Row) (t : Nat) (b : Bool) (n : Nat) :=
  (∀i,t≤i → i<t+n → ¬detector.fires (run x i)) ∧
  if b then detector.fires (run x (t+n))
  else ∀i,t+n≤i → ¬detector.fires (run x i)

variable {x : Row} {u : Prefix} {t n : Nat} {b : Bool}

theorem bit : ∀t : Fin 32,∀i : Fin 51,
    (alt t.val).testBit i.val=decide ((i.val+t.val)%2=0) := by decide +kernel

theorem fixed (w : West x) (p : Present x (-64) t u) (h : t<32) (g : lock t u=true) :
    ∀i : Int,i≤ -14 → run x t i=decide (i%2=0) := by
  rw [lock,decide_eq_true_eq] at g
  intro i hi
  by_cases l : i≤ -32
  · have q := persistent (x:=x) (a:= -32) (s:=0) (by decide) w t i l
    rwa [Nat.zero_add] at q
  let j := (i+64-↑t).toNat
  have jh : j<51-t := by unfold j;omega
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
    ∀s,t≤s → ¬detector.fires (run x s) := by
  intro s hs v
  have f := persistent (a:= -14) (by decide) (fixed w p h g) (s-t) (-14) (by decide)
  rw [Nat.add_sub_of_le hs] at f
  have q := v ⟨0,by decide⟩
  change run x s (-14)=false at q
  rw [q] at f
  contradiction

theorem test (p : Present x (-64) t u) (h : t<32) (g : 56-t≤u.1) :
    detector.fires (run x t) ↔ active t u=0 := by
  rw [fires]
  constructor
  · intro f
    have r := window p (by omega) (by omega) f
    rw [show ((-14:Int)-↑t-(-64)).toNat=50-t by omega] at r
    exact r
  intro f i hi
  rw [mark,←f,active,show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight]
  rw [show (-14:Int)-↑t+↑i= -64+↑(50-t+i:Nat) by omega]
  exact p _ (by omega)

theorem probe_sound (w : West x) (p : Present x (-64) t u) (h : t+n≤25)
    (g : probe b n t u=true) : Outcome x t b n := by
  induction n generalizing t u with
  | zero =>
    refine ⟨fun i r s => by omega,?_⟩
    cases b with
    | false => exact frozen w p (by omega) g
    | true =>
      change decide (56-t≤u.1 ∧ active t u=0)=true at g
      rw [decide_eq_true_eq] at g
      exact (test p (by omega) g.1).mpr g.2
  | succ n ih =>
    rw [probe,Bool.and_eq_true,decide_eq_true_eq] at g
    have z := ih p.next (by omega) g.2
    rw [Outcome,show t+1+n=t+(n+1) by omega] at z
    refine ⟨?_,z.2⟩
    intro i l r
    by_cases q : i=t
    · subst i;exact fun e => g.1.2 ((test p (by omega) g.1.1).mp e)
    exact z.1 _ (by omega) r

end Rule30.HiddenTile.Difference.Pivot
