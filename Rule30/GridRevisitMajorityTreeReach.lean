import Rule30.GridRevisitMajorityTreePath

/-!
Execution through every table record, including those outside the selected path. All suffixes remain in the same initial program.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

def Site (l : Program) (u : Input) (k n d s : Nat) :=
  ∃v w : Program, ∃j, l=v++entry n++w ∧ v.length=d ∧ Goes u v k j ∧ j/2=s

theorem sheetsSplit (f : Nat → Program) (h : i≤m) :
    ∃r, sheets f (m+1)=sheets f i ++ f i ++ r := by
  induction m with
  | zero => rw [show i=0 by omega];exact ⟨[],(List.append_nil _).symm⟩
  | succ m ih =>
    by_cases l : i=m+1
    · rw [l];exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨r,e⟩ := ih (by omega)
    exact ⟨r++f (m+1),by rw [sheets,e,List.append_assoc]⟩

theorem Site.extend (h : Site l u j n α β)
    (a : Goes u r k j) (w : Program) :
    Site (r++l++w) u k n (r.length+α) β := by
  obtain ⟨p,q,i,e,t,g,b⟩ := h
  exact ⟨r++p,q++w,i,by simp [e],by simp [t],a.append g,b⟩

theorem reaches (a : Allowed t path) (u : Input) (n k : Nat) :
    Site (compile t n) u k (index t n path) (offset t path) (k/2+pressure u t n path) := by
  induction t generalizing n k path with
  | nil =>
    cases path with
    | cons => exact False.elim a
    | nil => exact ⟨[],[],k,(List.append_nil _).symm,rfl,rfl,rfl⟩
  | cons m t h =>
    cases path with
    | nil => exact False.elim a
    | cons i p =>
      let f := fun i=>compile t (child n m t i)
      obtain ⟨r,e⟩ := sheetsSplit f a.1
      have b := (firstWeight u n (lag t) m).append
        (sheetsCredit (fun j=>close t (child n m t j) u) i)
      obtain ⟨j,g,w⟩ := b k
      have s := (h a.2 (child n m t i) j).extend g (r++poll false n (lag t) m)
      rw [List.length_append,sizePoll,sheetsLength (fun j=>length t (child n m t j)),w,
        Nat.add_assoc (k/2)] at s
      rw [compile,index,offset,pressure,e]
      simp only [List.append_assoc] at s ⊢
      exact s

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
