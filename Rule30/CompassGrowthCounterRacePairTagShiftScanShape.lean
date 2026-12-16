import Rule30.CompassGrowthCounterRacePairTagShiftScanWest

/-!
Closed forms for the unshifted run and the approach to the
extra zero. These are equalities of the complete ordinary
command tape, including all generated items behind older ones.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan

def prepend (i : Nat) (w : Tape) := if i%2=0 then w else false::w

variable {n k i : Nat}

private theorem four (a : Nat) :
    let c := cfg 0 (full (a+1))
    (after c 0).tape=full (a+1) ∧ (after c 1).tape=turn (a+1) ∧
    (after c 2).tape=full (a+1) ∧ (after c 3).tape=turn a := by
  have h : after (cfg 0 (full (a+1))) 2=cfg 2 (full (a+1)) := by
    change cfg 2 (full a ++ [true,false])=_
    rw [append]
  refine ⟨rfl,?_,congrArg CTS.Config.tape h,?_⟩
  · change (false::full a) ++ [true,false]=_
    rw [List.cons_append,append];rfl
  dsimp only
  rw [next _ 2,h]
  change (CTS.next (cfg 2 (true::false::full a))).tape=_
  simp [CTS.next,cfg,program,turn]

theorem plain (l : i≤8*block n) :
    (source (finite n) i).tape=prepend i (full (left n i)) := by
  by_cases e : i=8*block n
  · subst i
    rw [terminal,prepend,if_pos (by omega),left,
      show 2*block n-(8*block n+1)/4=0 by omega];rfl
  let j := i/4
  let a := 2*block n-j-1
  have m : j<2*block n := by unfold j;omega
  have p : source (finite n) (4*j)=cfg 0 (full (a+1)) := by
    change after (cfg 0 (full (2*block n))) (4*j)=_
    rw [remain (by omega),show 2*block n-j=a+1 by unfold a;omega]
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show 4*j≤i by unfold j;omega)
  have b : d<4 := by unfold j at f;omega
  rw [source] at p
  rw [source,f,plus,p]
  have g := four a
  dsimp only at g
  rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with rfl|rfl|rfl|rfl
  · rw [g.1,prepend,if_pos (by omega),left]
    congr 1;unfold a;omega
  · rw [g.2.1,prepend,if_neg (by omega),turn,left]
    congr 2;unfold a;omega
  · rw [g.2.2.1,prepend,if_pos (by omega),left]
    congr 1;unfold a;omega
  rw [g.2.2.2,prepend,if_neg (by omega),turn,left]
  congr 2;unfold a;omega

private theorem approach (m a : Nat) :
    let c := cfg 0 (pairs (m+2) (turn a))
    let w := turn (a+1)
    (after c 0).tape=pairs (m+2) (turn a) ∧ (after c 1).tape=(false::pairs (m+1) w) ∧
    (after c 2).tape=pairs (m+1) w ∧ (after c 3).tape=(false::pairs m w) := by
  have e : pairs (m+1) (turn a)++[true,false]=pairs (m+1) (turn (a+1)) := by
    rw [concat,turn,List.cons_append,append];rfl
  have h : after (cfg 0 (pairs (m+2) (turn a))) 2=cfg 2 (pairs (m+1) (turn (a+1))) :=
    congrArg (cfg 2) e
  refine ⟨rfl,?_,congrArg CTS.Config.tape h,?_⟩
  · change (false::pairs (m+1) (turn a)) ++ [true,false]=_
    rw [List.cons_append,e]
  dsimp only
  rw [next _ 2,h]
  change (CTS.next (cfg 2 (true::false::pairs m (turn (a+1))))).tape=_
  simp [CTS.next,cfg,program]

theorem before_shift (h : k≤n) (l : i<4*block k) :
    (source (extra n k) i).tape=
      prepend i (pairs (place k i) (turn (left n i-place k i))) := by
  let j := i/4
  let m := 2*(block k-j-1)
  let a := 2*(block n-block k)+j
  have u : block k≤block n := by unfold block;omega
  have g : j<block k := by unfold j;omega
  have p : source (extra n k) (4*j)=cfg 0 (pairs (m+2) (turn a)) := by
    change after (cfg 0 (pairs (2*block k) (turn (2*(block n-block k))))) (4*j)=_
    rw [moved (by omega),show 2*(block k-j)=m+2 by unfold m;omega]
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show 4*j≤i by unfold j;omega)
  have b : d<4 := by unfold j at f;omega
  rw [source] at p
  rw [source,f,plus,p]
  have q := approach m a
  dsimp only at q
  have k0 : place k (4*j+0)=m+2 := by unfold place m;omega
  have k1 : place k (4*j+1)=m+1 := by unfold place m;omega
  have k2 : place k (4*j+2)=m+1 := by unfold place m;omega
  have k3 : place k (4*j+3)=m := by unfold place m;omega
  rcases show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with rfl|rfl|rfl|rfl
  · rw [q.1,prepend,if_pos (by omega),k0]
    rw [show left n (4*j+0)-(m+2)=a by unfold left m a;omega]
  · rw [q.2.1,prepend,if_neg (by omega),k1]
    rw [show left n (4*j+1)-(m+1)=a+1 by unfold left m a;omega]
  · rw [q.2.2.1,prepend,if_pos (by omega),k2]
    rw [show left n (4*j+2)-(m+1)=a+1 by unfold left m a;omega]
  rw [q.2.2.2,prepend,if_neg (by omega),k3]
  rw [show left n (4*j+3)-m=a+1 by unfold left m a;omega]

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
