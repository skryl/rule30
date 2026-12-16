import Rule30.CompassGrowthCounterRacePairTagShiftWrite

/-!
Account for every generated item before it reaches the head.
No label participates in the read. A separate log of the ordinary
appendants proves the provenance of the pending pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def emitted (c : Config) : Tape :=
  if c.tape.head?=some true then program.rules c.phase else []

def writes (w : Tape) : Nat → Tape
  | 0 => []
  | i+1 => writes w i ++ emitted (source w i)

variable {w : Tape} {j k n : Nat}

theorem fifo (l : j≤w.length) :
    (source w j).tape=w.drop j ++ writes w j := by
  induction j with
  | zero => simp [source,after,iterateSource,CTS.initial,writes]
  | succ j ih =>
    have p := ih (by omega)
    have g : source w (j+1)=CTS.next (source w j) := next _ _
    rw [g,writes,←List.tail_drop]
    cases e : w.drop j with
    | nil =>
      have f := List.length_drop (l:=w) (i:=j)
      rw [e,List.length_nil] at f;omega
    | cons b u =>
      rw [e,List.cons_append] at p
      cases b <;> simp [CTS.next,emitted,p]

theorem suffix (n : Nat) : extra n n=finite n++[false] := by
  rw [extra,finite,full,concat,Nat.sub_self,Nat.mul_zero];rfl

theorem collect (n : Nat) :
    let b := block n
    writes (finite n) (4*b)=full b ∧ writes (extra n n) (4*b)=full b ∧
    source (finite n) (4*b)=cfg 0 (full b) ∧
    source (extra n n) (4*b)=cfg 0 (turn b) := by
  have p : source (finite n) (4*block n)=cfg 0 (full (block n)) := by
    change after (cfg 0 (full (2*block n))) _=_
    rw [remain (by omega),show 2*block n-block n=block n by omega]
  have q := arrive n n
  rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at q
  have l := (sizes n n (Nat.le_refl _)).1
  have a := fifo (w:=finite n) (j:=4*block n) (by omega)
  have b := fifo (w:=extra n n) (j:=4*block n) (by rw [suffix,List.length_append];simp [l])
  have e : (extra n n).drop (4*block n)=[false] := by
    rw [suffix,←l,List.drop_left]
  rw [e,q] at b
  rw [List.drop_eq_nil_of_le (by omega),List.nil_append,p] at a
  refine ⟨a.symm,?_,p,q⟩
  simp only [cfg,turn,List.cons_append,List.nil_append,List.cons.injEq,true_and] at b
  exact b.symm

theorem pending (h : k≤n) :
    let b := block k
    let a := 2*block n-b
    source (finite n) (4*b+2)=cfg 2 (full a) ∧
    source (extra n k) (4*b+2)=cfg 2 (turn a) := by
  have m : block k≤block n := by unfold block;omega
  let j := 2*block n-block k-1
  have g : 2*block n-block k=j+1 := by unfold j block at *;omega
  have u : source (finite n) (4*block k)=cfg 0 (full (j+1)) := by
    change after (cfg 0 (full (2*block n))) _=_
    rw [remain (by omega),g]
  have v := arrive n k
  rw [show 2*(block n-block k)+block k=j+1 by omega] at v
  rw [source] at u v
  dsimp only
  rw [source,source,plus _ (4*block k) 2,plus _ (4*block k) 2,u,v,g]
  refine ⟨?_,(loop j).1⟩
  change cfg 2 (full j++[true,false])=_
  rw [append]

theorem consumed (n : Nat) :
    let w := extra n n
    let b := block n
    source w (4*b+1)=cfg 1 (full b) ∧
    emitted (source w (4*b+1))=[true,false] ∧
    source w (4*b+2)=cfg 2 (turn b) ∧
    source w (4*b+3)=cfg 3 (full b) ∧ source w (4*b+4)=cfg 0 (turn b) := by
  have e := (collect n).2.2.2
  have p := (pending (Nat.le_refl n)).2
  rw [show 2*block n-block n=block n by omega] at p
  have u : source (extra n n) (4*block n+1)=cfg 1 (full (block n)) := by
    rw [source] at e
    rw [source,plus _ _ 1,e];rfl
  have v : source (extra n n) (4*block n+3)=cfg 3 (full (block n)) := by
    rw [source] at p
    change after _ (4*block n+2+1)=_
    rw [plus _ _ 1,p];rfl
  dsimp only
  rw [u,v,p]
  have f : 0<block n := by unfold block;omega
  rw [source] at e
  rw [source,plus _ _ 4,e]
  generalize block n=a at *
  cases a with
  | zero => omega
  | succ a => exact ⟨rfl,rfl,rfl,rfl,(loop a).2⟩

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
