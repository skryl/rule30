import Rule30.ForwardStorageState
import Rule30.TwinRelayPeriod

/-!
All finite lists end in the same alternating source. A recurrence
of memory 54 gives the periodic background. A single choice can
affect every later write on the default part of the tape.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def blank : Pair := ⟨false,true⟩
def defaults : Script := fun _ => blank
def wallpaper := stream defaults
def installed (u : List Pair) : Script := fun j => (u[j]?).getD blank

theorem ended (u : List Pair) (j : Nat) (a : u.length≤j) :
    installed u j=blank := by rw [installed,List.getElem?_eq_none a];rfl

theorem holds (u : List Pair) (j : Nat) (a : j<u.length) :
    installed u j=u[j] := by rw [installed,List.getElem?_eq_getElem a];rfl

theorem invert (s : Bool) : select s (toggle s blank)=(!s) := by cases s <;> rfl

theorem persistent (p : Script) (i : Nat) (a : ∀ j≥i,p j=blank) (s t : Bool) (k : Nat) :
    route p i s k=route p i t k ↔ s=t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [route,route,a _ (by omega),invert,invert,← ih]
    simp

theorem same_end (p : Script) (n : Nat) (a : ∀ j≥n,p j=blank) (k : Nat) (h : 54*n≤k) :
    stream p k=wallpaper k := by
  induction n generalizing p k with
  | zero =>
    have t : p=defaults := funext (fun j => a j (Nat.zero_le _))
    rw [t];rfl
  | succ n ih =>
    rw [show k=50+(k-50) by omega,wallpaper,rest,rest]
    exact prepare_local (fun j _ _ =>
      ih (tail p) (fun r t => a (r+1) (by omega)) j (by omega))

theorem Ready.aligned {x : Tape} {i : Nat} {s : Bool} {p : Script}
    (b : Ready x p i s) {n : Nat} (a : ∀ j≥n,p j=blank) (k : Nat) (u : 54*n≤k) :
    x (base i+k)=wallpaper k :=
  (congrFun b.supplies k).trans (same_end (shift p i) n
    (fun j v => a (i+j) (by omega)) k u)

theorem recurrence (j : Nat) : wallpaper (50+j)=prepare wallpaper j := rest defaults _

private def packed (x : Tape) (j n : Nat) :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).toNat

private theorem bounded (x : Tape) (j n : Nat) : packed x j n<2^n := by
  unfold packed
  simpa using (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).isLt

private theorem unpacked (x : Tape) (j n k : Nat) (u : k<n) :
    (packed x j n).testBit k=x (j+k) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).getLsbD k=_
  rw [BitVec.getLsb_ofBoolListLE]
  simp [List.getD,u]

theorem repeating : ∃ b r,0<r ∧ b+r≤2^54 ∧ Repeats wallpaper b r := by
  obtain ⟨b,t,l,u,e⟩ := Cascade.duplicate (2^54)
    (fun j => packed wallpaper j 54) (fun _ => bounded _ _ _)
  refine ⟨b,t-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases q : i<b+54
    · have v := congrArg (fun n : Nat => n.testBit (i-b)) e
      dsimp only at v
      rw [unpacked _ _ _ _ (by omega),unpacked _ _ _ _ (by omega),
        show b+(i-b)=i by omega,show t+(i-b)=i+(t-b) by omega] at v
      exact v.symm
    rw [show i+(t-b)=50+(i-50+(t-b)) by omega,recurrence,
      show i=50+(i-50) by omega,recurrence,Nat.add_sub_cancel_left]
    apply Loop.back_shift _ (by omega)
    intro j _ _
    apply Loop.back_shift _ (by omega)
    exact fun k _ _ => ih k (by omega) (by omega)

end Rule30.Twin.Dual.Storage
