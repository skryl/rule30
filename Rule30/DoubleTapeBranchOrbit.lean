import Rule30.DoubleTapeBranchCarry

/-! The two physical counters return after eight operations. On the
same trajectory a lower pair executes an exact four-state cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

variable {x : Row} {q r s u v w d : Bool}

theorem Pair.wide (h : Pair x q r s u v) (a : x 183=w) (b : x 182=d) :
    Strip x 19 (4*branchWord q r s u v+2*w.toNat+d.toNat) := by
  have lt := h.1
  change branchWord q r s u v < 131072 at lt
  have bw : w.toNat≤1 := by cases w <;> decide
  have bd : d.toNat≤1 := by cases d <;> decide
  refine ⟨by change _<524288;omega,?_,h.2.2⟩
  intro i hi
  change x (182+↑i)=_
  match i with
  | 0 =>
    change x 182=_
    rw [b,Nat.testBit_zero]
    cases d <;> simp <;> omega
  | 1 =>
    change x 183=_
    rw [a,Nat.testBit_succ,Nat.testBit_zero]
    cases w <;> simp <;> omega
  | k+2 =>
    rw [Nat.testBit_succ,Nat.testBit_succ,
      show (4*branchWord q r s u v+2*w.toNat+d.toNat)/2/2=branchWord q r s u v by omega,
      show (182:Int)+↑(k+2:Nat)=184+↑k by omega]
    exact h.2.1 k (by omega)

private theorem runTrail {v : Nat} (h : Strip x 19 v) (k : Nat) :
    Strip (frame x (101*k)) 19 (trail v k) := by
  induction k generalizing v x with
  | zero => rw [Nat.mul_zero,Ruler.origin,trail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,trail]
    exact ih h.chunk

theorem Pair.write (h : Pair x q r s u v) (a : x 183=w) (b : x 182=d) :
    frame x 16160 183=(w ^^ transfer q r s u v) ∧
    frame x 16160 182=(d ^^ deepTransfer q r s u v w) := by
  let y := attach x x 182 false
  have eq (j : Int) (hj : 183≤j) : y j=x j := if_pos (by omega)
  have same : Pair y q r s u v := by
    refine ⟨h.1,?_,?_⟩
    · intro i hi
      exact (eq _ (by omega)).trans (h.2.1 i hi)
    intro j hj
    exact (eq _ (by omega)).trans (h.2.2 j hj)
  have t := runTrail (same.wide ((eq 183 (by decide)).trans a) (by simp [y,attach] : y 182=false)) 160
  obtain ⟨f,g⟩ := transferTable q r s u v w
  have high : frame y 16160 183=(w ^^ transfer q r s u v) :=
    (t.2.1 1 (by decide)).trans f
  have low : frame y 16160 182=deepTransfer q r s u v w :=
    (t.2.1 0 (by decide)).trans g
  rw [show frame y 16160 182=(false ^^ (x 182 ^^ frame x 16160 182)) from
    attach.response x x 182 false 16160,b] at low
  refine ⟨(Ruler.same eq 16160 183 (by decide)).symm.trans high,?_⟩
  rw [←low]
  cases d <;> cases frame x 16160 182 <;> decide

private structure State where
  q : Bool
  r : Bool
  s : Bool
  u : Bool
  v : Bool
  w : Bool
  d : Bool
  deriving DecidableEq

private def State.next (c : State) : State :=
  ⟨!c.q,c.r ^^ c.q,c.s ^^ (c.q && !c.r),c.u ^^ (c.s && (c.q == c.r)),
   c.v ^^ lowerStep c.q c.r c.s c.u,c.w ^^ transfer c.q c.r c.s c.u c.v,
   c.d ^^ deepTransfer c.q c.r c.s c.u c.v c.w⟩

private def State.after (c : State) : Nat → State
  | 0 => c
  | i+1 => (State.after c i).next

private def State.reads (c : State) (x : Row) :=
  Pair x c.q c.r c.s c.u c.v ∧ x 183=c.w ∧ x 182=c.d

private theorem State.motion {c : State} (h : c.reads x) (i : Nat) :
    (c.after i).reads (cycle x i) := by
  induction i with
  | zero => rw [cycle,Nat.mul_zero,Ruler.origin,State.after];exact h
  | succ i ih =>
    rw [show cycle x (i+1)=frame (cycle x i) 16160 by
      rw [cycle,cycle,Nat.mul_succ,add],State.after]
    exact ⟨ih.1.next,ih.1.write ih.2.1 ih.2.2⟩

def polarity (q r s u v : Bool) :=
  if q then (if s then u else r && (u ^^ v))
  else if s then (if r then v else (u ^^ v)) else u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem State.cycle8 (c : State) :
    c.after 8={c with w:= !c.w,d:= c.d ^^ (c.w ^^ polarity c.q c.r c.s c.u c.v)} := by
  cases c
  decide +revert +kernel

theorem Pair.eight (h : Pair x q r s u v) :
    Pair (cycle x 8) q r s u v ∧ cycle x 8 183=(!x 183) ∧
    cycle x 8 182=(x 182 ^^ (x 183 ^^ polarity q r s u v)) := by
  have c : State.reads ⟨q,r,s,u,v,x 183,x 182⟩ x := ⟨h,rfl,rfl⟩
  have e := State.motion c 8
  rw [State.cycle8] at e
  exact e

theorem Pair.sixteen (h : Pair x q r s u v) :
    Pair (cycle x 16) q r s u v ∧ cycle x 16 183=x 183 ∧
    cycle x 16 182=(!x 182) := by
  obtain ⟨a,b,c⟩ := h.eight
  obtain ⟨d,e,f⟩ := a.eight
  rw [show cycle (cycle x 8) 8=cycle x 16 by rw [cycle,cycle,cycle,←add]] at d e f
  rw [b,Bool.not_not] at e
  rw [b,c] at f
  refine ⟨d,e,f.trans ?_⟩
  exact (show ∀ a b c : Bool, ((a ^^ (b ^^ c)) ^^ ((!b) ^^ c))=(!a) by decide) _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
