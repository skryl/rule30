import Rule30.TrackLyricWestProbeFork
import Rule30.TrackLyricWestRapidFixedLimit

/-! For each source program and each counter lower bound, two
compiled configurations require opposite generated-head decisions
with identical end address and identical countdown. No decision
function seeing only those controls, even augmented by the input
length and the current command number, can make both choices. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Rapid.Code (tape)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1800

theorem starts (b : Two.CM.Table) (x y : Nat) :
    ∃w,tape b x y=Weave.input (false::w) := by
  obtain ⟨v,e⟩ := Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
    (Weave.Counter.Small.machine Universal.program)
    (Weave.Counter.Small.input (Half.start b x y))
  change Weave.input (Binary.word Universal.program (Half.start b x y))=true::v at e
  change ∃w,Weave.input (Binary.word Universal.program (Half.start b x y))=_
  cases g : Binary.word Universal.program (Half.start b x y) with
  | nil => rw [g] at e;contradiction
  | cons a u =>
    cases a
    · exact ⟨_,rfl⟩
    rw [g] at e
    simp [Weave.input,Weave.letter] at e

theorem pair (b : Two.CM.Table) (A : Nat) :
    ∃x y i j,A≤x ∧ x<i ∧ i≤A+5 ∧ y≤A+5 ∧ j≤A+5 ∧
      contrary Fixed.source (tape b x y) (tape b i j) := by
  let M := A+5
  let a := fun i => A+min i 5
  have l (i : Nat) : a i≤M := by unfold a M;omega
  let y := fun i => Classical.choose (Rapid.Code.band b M (a i) (l i))
  have q (i : Nat) : y i≤M ∧ Half.rank b M 0≤Half.rank b (a i) (y i) ∧
      Half.rank b (a i) (y i)<Half.rank b M 0+5 :=
    Classical.choose_spec (Rapid.Code.band b M (a i) (l i))
  let d := fun i => Half.rank b (a i) (y i)-Half.rank b M 0
  have g (i : Nat) : d i<5 := by unfold d;have := q i;omega
  obtain ⟨r,s,before,last,h⟩ := Cascade.duplicate 5 d g
  have e : Half.rank b (a r) (y r)=Half.rank b (a s) (y s) := by
    have := q r
    have := q s
    unfold d at h
    omega
  have z : a r<a s := by unfold a;omega
  refine ⟨_,_,_,_,Nat.le_add_right _ _,z,l s,(q r).1,(q s).1,?_⟩
  have eq := Rapid.Code.length b e
  obtain ⟨u,m⟩ := starts b (a r) (y r)
  obtain ⟨v,n⟩ := starts b (a s) (y s)
  rw [m,n] at eq ⊢
  rw [Weave.length,Weave.length,List.length_cons,List.length_cons] at eq
  apply fork Fixed.P (by omega)
  intro y
  rw [y] at m
  exact Nat.ne_of_lt z (Rapid.Code.remove b (m.trans n.symm))

theorem needsData (b : Two.CM.Table) (A : Nat) (choose : Nat → Nat → Nat → Bool) :
    ∃x y,A≤x ∧ x≤A+5 ∧ y≤A+5 ∧ ∃k n t a,
      fresh Fixed.source (tape b x y) k n t a ∧
      choose (tape b x y).length k n≠a := by
  obtain ⟨x,y,i,j,h,l,m,r,q,e,k,n,t,u,a,c,d,f,g,_⟩ := pair b A
  by_cases z : choose (tape b x y).length k n=a
  · rw [e] at z
    exact ⟨i,j,by omega,m,q,_,_,_,_,f,by rw [z];exact g⟩
  exact ⟨x,y,h,by omega,r,_,_,_,_,d,z⟩

end Rule30.TrackLyric.West.Probe.Roll
