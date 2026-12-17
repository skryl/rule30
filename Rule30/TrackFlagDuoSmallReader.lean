import Rule30.TrackFlagDuoSmallReady

/-! Fourteen states suffice on both universal interpreters. The
smaller control has the same report times as the general counter
on each physical input stream. -/
namespace Rule30.TrackFlag.Walk.Duo.Small
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts firstRule)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1800000

def pack : State → Fin 14
  | .idle none => 0
  | .idle (some b) => ⟨1+b.1.toNat+2*b.2.toNat,by
      rcases b with ⟨i,j⟩
      cases i <;> cases j <;> decide⟩
  | .flight i => ⟨5+i.val,by omega⟩
  | .pending => 13

def unpack (n : Fin 14) : State :=
  if n.val=0 then .idle none
  else if n.val<5 then .idle (some (decide ((n.val-1)%2=1),decide (3≤n.val)))
  else if _h : n.val=13 then .pending
  else .flight ⟨n.val-5,by omega⟩

theorem roundTrip (s : State) : unpack (pack s)=s := by
  cases s with
  | idle b =>
    cases b with
    | none => rfl
    | some b => rcases b with ⟨i,j⟩;cases i <;> cases j <;> rfl
  | pending => rfl
  | flight i =>
    simp only [pack,unpack]
    rw [if_neg (by omega),if_neg (by omega),dif_neg (by omega)]
    congr 1
    exact Fin.ext (by simp only;omega)

theorem atTick {p : CTS.Program} (a : Starts p) (w : Word) (t : Nat) :
    hit (input p ((Queue.code p).row w)) (t+1)=true ↔
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  have q : input p=view p := by funext x t;rw [input,addressCorrect];rfl
  rw [q]
  refine ⟨fun h => Duo.exact (safe h),?_⟩
  rintro ⟨e,g,h,rfl⟩
  exact detected a g h

theorem same {p : CTS.Program} (a : Starts p) (w : Word) (t : Nat) :
    hit (input p ((Queue.code p).row w)) t=Duo.hit (input p ((Queue.code p).row w)) t := by
  cases t with
  | zero => rfl
  | succ t => exact Bool.eq_iff_iff.mpr ((atTick a w t).trans (Duo.atTick a w t).symm)

theorem tail {p : CTS.Program} (a : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ hit (input p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [same a w,Duo.tail a]

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit (input Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit (input Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Walk.Duo.Small
