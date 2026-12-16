import Rule30.DoubleRelayBobbinTrackTimingDrain

/-! The final twenty commands are identical for every nonempty zero tail.
Ten commands before exhaustion the raw tape has only its head high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false

theorem final_sweep (P : Word) (hP : 0<P.length) (p : Bool) (n : Nat) (hn : 0<n) :
    iterateSource CTS.next (Weave.start (machine P).compile (p,List.replicate n false))
      (20*mass p n-20)=Weave.start (machine P).compile (true,[false]) := by
  generalize d : mass p n=r
  induction r using Nat.strongRecOn generalizing n p with
  | ind r ih =>
    by_cases a : r≤1
    · have m : p=true ∧ n=1 ∧ r=1 := by cases p <;> simp [mass] at d ⊢ <;> omega
      rcases m with ⟨rfl,rfl,rfl⟩
      rfl
    obtain ⟨q,k,u,b,c⟩ := division P p n
    rw [d] at b c
    have v := zero_cost P p n hP
    have kpos : 0<k := by unfold mass at b;omega
    rw [show 20*r-20=Weave.cost (machine P).compile (p,List.replicate n false)+
        (20*mass q k-20) by omega, Code.plus, Weave.step, Machine.exactly, u]
    exact ih _ (show mass q k<r by omega) q k kpos rfl

theorem last20 (P : Word) (hP : 0<P.length) (n : Nat) (hn : 0<n) :
    iterateSource CTS.next (Weave.start (machine P).compile (false,List.replicate n false))
      (40*n-20)=Weave.start (machine P).compile (true,[false]) := by
  rw [show 40*n=20*mass false n by simp [mass];omega]
  exact final_sweep P hP false n hn

theorem singleton10 (P : Word) :
    iterateSource CTS.next (Weave.start (machine P).compile (true,[false])) 10 =
      ⟨⟨6,by change 6<8;decide⟩,true::List.replicate 9 false⟩ := by
  have d := Weave.middleAt (machine P).compile (true,[false])
  rw [show 8*(true,[false]).2.length = 8 from rfl] at d
  rw [show (10:Nat)=8+2 from rfl,Code.plus,d]
  rfl

theorem last10 (P : Word) (hP : 0<P.length) (n : Nat) (hn : 0<n) :
    iterateSource CTS.next (Weave.start (machine P).compile (false,List.replicate n false))
      (40*n-10)=⟨⟨6,by change 6<8;decide⟩,true::List.replicate 9 false⟩ := by
  rw [show 40*n-10=40*n-20+10 by omega,Code.plus,last20 _ hP _ hn,singleton10]

end Rule30.DoubleRelay.Bobbin.Track.Timing
