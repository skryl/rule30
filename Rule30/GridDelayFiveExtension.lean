import Rule30.GridDelayFiveAct

/-!
The four controller bits are the first four storage rays, in order.
The rest of the register has no last address. Every finite word,
including all four controller bits, recurs on this one five-cell seed.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)
open Transit.Front (Rays)

def span (j : Nat) := 4+2*(8*2^j)
def change (j d : Nat) := decide (frame seed (8*2^j) (3-↑d)≠seed (3-↑d))
def tap (j : Nat) : Int := 3-↑(Odometer.first (change j) (span j))

theorem witness (j : Nat) : change j (span j)=true := by
  have p : 0<8*2^j := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  rw [change,frame,show 3-↑(span j)+↑(8*2^j:Nat)= -1-↑(8*2^j:Nat) by unfold span;omega,
    (edge.after _).1,edge.2 _ (by unfold span;omega)]
  rfl

theorem rays : Rays seed 8 tap := by
  intro j
  obtain ⟨_,prev,last⟩ := Odometer.first_spec (change j) (span j)
  let d := Odometer.first (change j) (span j)
  have a : change j d=true := by
    cases q : change j d
    · rw [←q,show d=span j from last q,witness]
    rfl
  refine ⟨of_decide_eq_true a,?_⟩
  intro i h
  by_cases l : 3<i
  · exact ((forever _).2 _ l).trans (start.2 i l).symm
  have z : change j (3-i).toNat=false := prev _ (by unfold tap at h;omega)
  rw [change,show 3-↑(3-i).toNat=i by omega,decide_eq_false_iff_not,Decidable.not_not] at z
  exact z

def head (i : Fin 4) : Int :=
  if i.val=0 then -3 else if i.val=1 then -4 else if i.val=2 then -12 else -13

theorem location (i : Fin 4) : tap i.val=head i := by
  have q : ∀ (k : Fin 4) (j : Fin 17),
      let v := (pack (phase (2^k.val))).testBit j.val
      let w := (pack zero).testBit j.val
      (-13+↑j.val=head k → v≠w) ∧ (head k< -13+↑j.val → v=w) := by decide +kernel
  have b : -13≤head i ∧ head i≤-3 := (show ∀ i,-13≤head i ∧ head i≤-3 by decide) i
  have h := (forever (2^i.val)).1
  apply (rays i.val).unique
  constructor
  · let n := (head i+13).toNat
    have f := (q i ⟨n,by unfold n;omega⟩).1 (by dsimp [n];omega)
    rw [←h n (by unfold n;omega),←start.1 n (by unfold n;omega),
      show (-13:Int)+↑n=head i by unfold n;omega] at f
    exact f
  intro j l
  by_cases d : 3<j
  · exact ((forever _).2 _ d).trans (start.2 _ d).symm
  let n := (j+13).toNat
  have f := (q i ⟨n,by unfold n;omega⟩).2 (by dsimp [n];omega)
  rw [←h n (by unfold n;omega),←start.1 n (by unfold n;omega),
    show (-13:Int)+↑n=j by unfold n;omega] at f
  exact f

theorem positions : tap 0= -3 ∧ tap 1= -4 ∧ tap 2= -12 ∧ tap 3= -13 :=
  ⟨location 0, location 1, location 2, location 3⟩

theorem depth (j : Nat) : -1-2*↑(8*2^j:Nat)≤tap j ∧ tap j≤-3-↑j := by
  have p := rays.upper j
  rw [positions.1] at p
  have b := (Odometer.first_spec (change j) (span j)).1
  exact ⟨by unfold tap; unfold span at *;omega,p⟩

def target (s : Bits) (w : Nat → Bool) (j : Nat) : Bool :=
  if j=0 then s.a else if j=1 then s.b else if j=2 then s.d else if j=3 then s.e else w (j-4)

theorem every (s : Bits) (w : Nat → Bool) (n : Nat) :
    ∃ q<2^(n+4),∀ d,
      let m := q+2^(n+4)*d
      let x := frame seed (8*m)
      mark x ∧ read x=s ∧
      (∀ j<n,x (tap (j+4))=w j) ∧ read (frame x 8)=advance s := by
  obtain ⟨q,p,z⟩ := Ladder.exhaustive rays 0 0 (n+4) (target s w)
  refine ⟨q,p,?_⟩
  intro d
  let m := q+2^(n+4)*d
  have a (j : Nat) (l : j<n+4) : frame seed (8*m) (tap j)=target s w j := by
    simpa only [Ladder.phase,Ladder.delay,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
      using z d j l
  have h : read (frame seed (8*m))=s := by
    rw [read,←positions.1,←positions.2.1,←positions.2.2.1,←positions.2.2.2,
      a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)]
    rfl
  refine ⟨(marker (8*m)).mpr (by omega),h,?_,?_⟩
  · intro j l
    have g := a (j+4) (by omega)
    simpa [target] using g
  exact (holds (update (forever m))).trans (congrArg advance ((register m).symm.trans h))

theorem same_all (i n : Nat) (w : Nat → Bool) :
    ∃ q<2^n,∀ d,∀ j<n,frame seed (8*2^i*(q+2^n*d)) (tap (i+j))=w j := by
  simpa only [Ladder.phase,Ladder.delay,Nat.zero_add] using Ladder.exhaustive rays i 0 n w

theorem recycle (n : Nat) (w : Nat → Bool) (z : Row) (g : ∀ j> -3,z j=seed j) :
    let y := Ladder.transplant seed 8 tap 0 0 n w z
    Rightmost (frame y (8*2^n)) y (tap n) := by
  have a := Ladder.reusable rays 0 0 n w z (by rw [Ruler.origin,positions.1];exact g)
  simpa only [Ladder.delay,Nat.pow_zero,Nat.mul_one,Nat.zero_add] using a

end Rule30.Grid.DelayWord.Five
