import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteResolveRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The separate intervention sets a single generated operand at
the sixth tick. All of the previous input may be arbitrary.
The later command receives exactly the assigned value.
-/

namespace Field.Write.Resolve
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}


def assign (x : Tape) (n : Nat) (b : Bool) :=
  RingScan.replace (steps x 6) (n+2) b

theorem setup (a b : Bool) (r : Fin 17) :
    (if r.val=0 then b else (present a).testBit r.val)=(present b).testBit r.val := by
  decide +revert +kernel

theorem trial (hn : 2≤n) (h : Running x n i c) (p : drop x n=load pol s) (b : Bool) :
    let y := steps (assign x n b) 86
    Running y (n+137) 0 b ∧ drop y (n+137)=s := by
  have g : ∀r<n+2,steps x 6 r=assign x n b r :=
    fun _ e => (if_neg (Nat.ne_of_lt e)).symm
  have a := Race.Guard.agree (by omega) (inlet hn (headTrace h) p) g
  refine receive hn a ?_ ?_
  · intro j l
    simp only [assign,RingScan.replace,show (n+2+j=n+2)=(j=0) by simp,
      window (headTrace h) p j l]
    exact setup _ _ ⟨j,l⟩
  rw [←after hn p]
  funext j
  rw [drop,drop]
  exact if_neg (by omega : n+19+j≠n+2)

theorem pair (hn : 2≤n) (h : Running x n i c) (a : ∀j<n,x j=y j)
    (p : drop x n=load pol s) (q : drop y n=load d s) :
    steps y 6=assign x n (bit d i c) := by
  have g := Machine.Fixed.localState hn h a
  have low : ∀j<n+2,x j=y j := by
    intro j l
    by_cases r : j<n
    · exact a j r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
    change drop x n k=drop y n k
    rw [p,q,load,load,Rec.concat,Rec.concat,if_pos (by omega),if_pos (by omega)]
    have e (b t : Bool) (u : Fin 2) : (key b).testBit u.val=(key t).testBit u.val := by
      decide +revert +kernel
    exact e pol d ⟨k,by omega⟩
  funext r
  by_cases l : r<n+2
  · rw [assign,RingScan.replace,if_neg (by omega),Machine.Fixed.tickSame low _ _ l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+2≤r)
  by_cases m : j<17
  · rw [assign,RingScan.replace,window (headTrace h) p _ m,window (headTrace g) q _ m,bit]
    simp only [show (n+2+j=n+2)=(j=0) by simp]
    exact (setup _ _ ⟨j,m⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 17≤j)
  rw [assign,RingScan.replace,if_neg (by omega),←Nat.add_assoc]
  exact congrFun ((after hn q).trans (after hn p).symm) k

theorem different (hn : 2≤n) (h : Running x n i c) (a : ∀j<n,x j=y j)
    (p : drop x n=load false s) (q : drop y n=load true s) (r : Nat) :
    steps x 6 r≠steps y 6 r ↔ r=n+2 := by
  rw [pair hn h a p q,assign,RingScan.replace]
  split
  · subst r
    rw [pin h p]
    unfold bit test
    cases (i==0) <;> cases c <;> simp
  simp_all only [ne_eq,not_true_eq_false]

end Field.Write.Resolve

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
