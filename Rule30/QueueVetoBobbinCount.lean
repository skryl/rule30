import Rule30.QueueVetoBobbinSource

/-! Different fixed-width labels give different physical ages even
when their decisions agree. All have unbounded productive history. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open ForwardLoom.Bobbin.Logic (bit)

def moment (w : Word) := age (index w.length) (tape w)
def writes (n : Nat) := 199*n+84
def writeAt (n j : Nat) := 5*(54*n+32+j)+1

theorem retained {v w : Word} (h : v.length=w.length)
    (g : printed (save v)=printed (save w)) : v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons b v ih =>
    cases w with
    | nil => simp at h
    | cons c w =>
      rw [show save (b::v)=pair b++save v from rfl,
        show save (c::w)=pair c++save w from rfl,concatenate,concatenate] at g
      have z : (printed (pair b)).length=(printed (pair c)).length := by
        cases b <;> cases c <;> rfl
      have e := List.append_inj_left g z
      have r : b=c := by cases b <;> cases c <;> revert e <;> decide +kernel
      simp only [List.length_cons] at h
      rw [r,ih (by omega) (List.append_inj_right g z)]

theorem distinct {v w : Word} (h : v.length=w.length) (g : moment v=moment w) : v=w := by
  rw [moment,moment,h,age,age] at g
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g
  have u := Queue.Binary.injective (tape v) (tape w) (by omega)
  rw [tape,tape,recall,recall] at u
  have k : (leading v++printed (save v)).length=(leading w++printed (save w)).length := by
    rw [List.length_append,List.length_append,leadLength,leadLength,(lengths v).2,(lengths w).2,h]
  have m := List.append_inj_left u (by rw [List.length_append,k,h,List.length_append (as:=leading w++printed (save w))])
  exact retained h (List.append_inj_right (List.append_inj_left m k) (by rw [leadLength,leadLength,h]))

theorem fill (a b : Nat) : zeros (a+b)=zeros a++zeros b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add];exact congrArg (false::·) ih

theorem productive (w : Word) (j : Nat) (h : j<writes w.length) :
    let i := writeAt w.length j
    i<second w.length ∧ ∃u, (current w i).tape=true::u ∧
      (current w (i+1)).tape=u++Y := by
  let v := bundle (invert w)++tests w.length++bundle w++save w++zeros j
  let z := zeros (writes w.length-(j+1))
  have p : records w=v++false::z := by
    have e : filler w.length=zeros j++false::z := by
      rw [show false::z=zeros (writes w.length-(j+1)+1) from rfl,←fill,
        show j+(writes w.length-(j+1)+1)=writes w.length by omega]
      rfl
    rw [records,e,←List.append_assoc]
  have l : v.length=54*w.length+32+j := by
    have e := (sizes w).1
    rw [p,List.length_append,List.length_cons,show z=zeros _ from rfl,zeroLength,count] at e
    unfold writes at e h;omega
  let a := v.flatMap bit++[false]
  have d : a.length=writeAt w.length j := by
    have g := ForwardLoom.Bobbin.Fifo.load.length v
    rw [l] at g
    exact g
  let b := [true,false,false,false]++load z
  have e : input w=a++b := by
    rw [input,p,load,List.flatMap_append,List.append_assoc]
    unfold a b
    rw [List.flatMap_cons,List.append_assoc,List.append_assoc]
    rfl
  let i := writeAt w.length j
  have f := sweep (t:=0) (w:=input w) (x:=a) (y:=b) e
  rw [d,Nat.zero_add] at f
  let u := [false,false,false]++load z++children (scan 0 a).ones
  have r : (current w i).tape=true::u := f
  refine ⟨by unfold writes at h;unfold writeAt second count;omega, u,r,?_⟩
  have m : HiddenTile.Ivy.Fifo.table program i=Y := by
    have q : HiddenTile.Ivy.Fifo.cursor program i=⟨1,by decide⟩ := by
      apply Fin.ext;change writeAt w.length j%5=1;unfold writeAt;omega
    rw [HiddenTile.Ivy.Fifo.table,q];rfl
  change HiddenTile.Ivy.Fifo.line program (input w) (i+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,m,show HiddenTile.Ivy.Fifo.line program (input w) i=true::u from r]
  rfl

end Rule30.QueueVeto.Bobbin
