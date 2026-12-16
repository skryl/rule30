import Rule30.CyclicScanHornRepairGeneration

/-! The actual original tape changes from 10^(2p) to 0^(2p)10 and finally 10 before the mark. The quiet orbit alternates 010 and 10. At every original read up to the mark the complete unedited queue is exactly its Siren encoding. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Test

def initialState (p : Nat) (b : Bool) := CTS.initial original.prog (input p b)
def originalAt (p : Nat) (b : Bool) (j : Nat) := after (initialState p b) j

theorem originalWait (p : Nat) (b : Bool) (n : Nat) (h : n≤2*p) :
    originalAt p b (n+1)=Seal.state original (n+1)
      (List.replicate (2*p-n+if b then 0 else 1) false++[true,false]) := by
  induction n with
  | zero =>
    rw [originalAt,initialState,Seal.begin,Siren.after,iterateSource,input,Seal.consume]
    rfl
  | succ n ih =>
    have a := ih (by omega)
    rw [show 2*p-n+(if b then 0 else 1)=2*p-n.succ+(if b then 0 else 1)+1 by omega,
      List.replicate_succ,List.cons_append] at a
    rw [originalAt,add _ n.succ,←originalAt,a,Siren.after,iterateSource,Seal.consume]
    simp [iterateSource,Bell.emit]

theorem originalArrival (p : Nat) (b : Bool) :
    originalAt p b (date p)=
      Seal.state original (date p) ((if b then [] else [false])++[true,false]) := by
  have e := originalWait p b (2*p) (by omega)
  rw [Nat.sub_self,Nat.zero_add] at e
  cases b <;> exact e

theorem originalQuiet (p n : Nat) :
    originalAt p false (date p+n)=Seal.state original (date p+n)
      (if n%2=0 then [false,true,false] else [true,false]) := by
  induction n with
  | zero => exact originalArrival p false
  | succ n ih =>
    rw [originalAt,show date p+n.succ=date p+n+1 from rfl,add _ (date p+n),←originalAt,ih]
    by_cases h : n%2=0
    · rw [if_pos h,if_neg (by omega),Siren.after,iterateSource,Seal.consume]
      rfl
    have v : Bell.phase original (date p+n)=⟨0,by decide⟩ :=
      Fin.ext (by change (date p+n)%2=0;unfold date;omega)
    rw [if_neg h,if_pos (by omega),Siren.after,iterateSource,Seal.consume,Bell.emit,v]
    rfl

theorem originalBefore (p : Nat) (b : Bool) (j : Nat) (h : j<date p) :
    ¬original.marked (originalAt p b j) := by
  cases j with
  | zero => exact fun q => (by have a : (0:Nat)=1 := congrArg Fin.val q.1;omega)
  | succ n =>
    unfold date at h
    rw [originalWait _ _ _ (by omega),show 2*p-n+(if b then 0 else 1)=
      2*p-n.succ+(if b then 0 else 1)+1 by omega,List.replicate_succ,List.cons_append]
    exact fun q => (by have a : some false=some true := q.2;contradiction)

theorem sourceFirst (p : Nat) : First original (initialState p true) (date p) := by
  refine ⟨?_,originalBefore p true⟩
  change original.marked (originalAt p true (date p))
  rw [originalArrival]
  exact ⟨Fin.ext (by change date p%2=1;unfold date;omega),rfl⟩

theorem reports (p : Nat) (b : Bool) :
    Halts CTS.next original.marked (initialState p b) ↔ b=true := by
  refine ⟨?_,by rintro rfl;exact ⟨date p,(sourceFirst p).1⟩⟩
  rintro ⟨j,g⟩
  by_cases h : j<date p
  · exact False.elim (originalBefore p b j h g)
  cases b
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    change original.marked (originalAt p false (date p+n)) at g
    rw [originalQuiet] at g
    split at g
    · have : some false=some true := g.2
      contradiction
    have v := congrArg Fin.val g.1
    change (date p+n)%2=1 at v
    unfold date at v
    omega
  rfl

theorem joined (p : Nat) (b : Bool) (j : Nat) (h : b=true → j≤date p) :
    queue p (clean b) (4*j)=encode (originalAt p b j).tape := by
  have q : ∀n,encode (List.replicate n false++[true,false])=zeros n++long := by
    intro n
    unfold zeros long encode plain
    rw [List.map_append,join]
  by_cases u : j≤date p
  · cases j with
    | zero => rfl
    | succ n =>
      unfold date at u
      rw [waitingAt _ _ _ (by omega),originalWait _ _ _ (by omega),Seal.state]
      exact (q _).symm
  have v : b=false := by cases b <;> first | rfl | exact False.elim (u (h rfl))
  subst b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge u))
  rw [quiet,originalQuiet]
  split <;> rfl

end Rule30.CyclicScan.HornRepair
