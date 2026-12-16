import Rule30.CompassGrowthCounterRacePairTagShiftAlarm

/-!
The ordinary table is (10,10,ε,10). The unshifted queue consumes
one pair of 10 per four commands, even for its last pair. Inserting
one zero rotates every subsequent pair onto the productive phases.
Neither conclusion assumes a source runtime bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def program : CTS.Program where
  size := 4
  positive := by decide
  rules i := if i.val=2 then [] else [true,false]

abbrev Config := CTS.Config program
def cfg (p : Fin 4) (w : Tape) : Config := ⟨p,w⟩

def pairs : Nat → Tape → Tape
  | 0,w => w
  | k+1,w => true::false::pairs k w

def full (a : Nat) := pairs a []
def turn (a : Nat) := false::full a
def finite (n : Nat) := full (2*block n)
def extra (n k : Nat) := pairs (2*block k) (turn (2*(block n-block k)))
def after (c : Config) := iterateSource CTS.next c
def source (w : Tape) := after (CTS.initial program w)

variable {w : Tape} {a i j m n k : Nat} {c : Config}

theorem plus (c : Config) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem next (c : Config) (m : Nat) : after c (m+1)=CTS.next (after c m) := plus c m 1

theorem concat (a : Nat) (u w : Tape) : pairs a u ++ w=pairs a (u++w) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [pairs,ih]

theorem join (a b : Nat) : pairs a (full b)=full (a+b) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add,pairs,ih];rfl

theorem append (a : Nat) : full a ++ [true,false]=full (a+1) := by
  rw [full,concat]
  exact join a 1

theorem width (a : Nat) (w : Tape) : (pairs a w).length=2*a+w.length := by
  induction a with
  | zero => simp [pairs]
  | succ a ih => simp [pairs,ih];omega

theorem sizes (n k : Nat) (h : k≤n) :
    (finite n).length=4*block n ∧ (extra n k).length=4*block n+1 := by
  simp [finite,extra,turn,full,width]
  <;> unfold block <;> omega

theorem discard (w : Tape) :
    after (cfg 2 (true::false::w)) 2=cfg 0 w := by
  simp [after,iterateSource,CTS.next,cfg,program];decide

theorem drain (a : Nat) : after (cfg 0 (full (a+1))) 4=cfg 0 (full a) := by
  change after (cfg 2 (full a ++ [true,false])) 2=_
  rw [append];exact discard _

theorem slide (w : Tape) :
    after (cfg 0 (pairs 2 w)) 4=cfg 0 (w++[true,false]) := discard _

theorem loop (a : Nat) :
    let c := cfg 0 (turn (a+1))
    after c 2=cfg 2 (turn (a+1)) ∧ after c 4=c := by
  have f (p : Fin 4) : cfg p (false::(full a ++ [true,false]))=cfg p (turn (a+1)) := by
    rw [append];rfl
  have g : after (cfg 0 (turn (a+1))) 2=cfg 2 (turn (a+1)) := f 2
  refine ⟨g,(plus _ 2 2).trans ?_⟩
  rw [g,←f 0]
  change after (cfg 2 (false::true::false::full a)) 2=_
  simp [after,iterateSource,CTS.next,cfg,program]
  <;> decide

theorem shifted (h : 0<a) (j : Nat) :
    after (cfg 0 (turn a)) (4*j)=cfg 0 (turn a) := by
  cases a with
  | zero => omega
  | succ a =>
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,plus,ih];exact (loop a).2

theorem remain (l : j≤a) : after (cfg 0 (full a)) (4*j)=cfg 0 (full (a-j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,plus,ih (by omega),show a-j=a-(j+1)+1 by omega,drain]

theorem moved (l : j≤m) (a : Nat) :
    after (cfg 0 (pairs (2*m) (turn a))) (4*j)=
      cfg 0 (pairs (2*(m-j)) (turn (a+j))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,plus,ih (by omega),show 2*(m-j)=2*(m-(j+1))+2 by omega]
    change after (cfg 0 (pairs 2 (pairs (2*(m-(j+1))) (turn (a+j))))) 4=_
    rw [slide,concat,turn,List.cons_append,append];rfl

theorem arrive (n k : Nat) :
    source (extra n k) (4*block k)=cfg 0 (turn (2*(block n-block k)+block k)) := by
  have h := moved (Nat.le_refl (block k)) (2*(block n-block k))
  rw [Nat.sub_self,Nat.mul_zero,pairs] at h
  exact h

theorem terminal (n : Nat) :
    source (finite n) (8*block n)=cfg 0 [] := by
  rw [show 8*block n=4*(2*block n) by omega]
  change after (cfg 0 (full (2*block n))) _=_
  rw [remain (Nat.le_refl _),Nat.sub_self]
  rfl

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
