import Rule30.CyclicScanHornRepairBlock

/-! The first ordinary appendant is queued behind all the older zeros. The live first flag is subsequently queued behind its own four trailing zeros. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Key Mode Edit Test
variable {p : Nat} {s : Test} {j : Nat} {a b : Word}

def Fits (p : Nat) (s : Test) (j : Nat) :=
  ∃u,queue p s (4*j)=(block p s j).1 ++ u

theorem fits (e : block p s j=(a,b)) {u : Word} (h : queue p s (4*j)=a++u) :
    Fits p s j := ⟨u,by rw [e];exact h⟩

theorem progress (e : block p s j=(a,b)) (u : Word) (h : queue p s (4*j)=a++u) :
    queue p s (4*(j+1))=u++b := by
  have v := congrArg Prod.fst e
  have w := congrArg Prod.snd e
  change (block p s j).1=a at v
  change (block p s j).2=b at w
  rw [←v] at h
  rw [show 4*(j+1)=4*j+1+1+1+1 by omega,queue,queue,queue,queue,h,←w]
  unfold block
  simp only [List.cons_append,List.nil_append,List.tail_cons,List.append_assoc]

def zeros (n : Nat) : Word := encode (List.replicate n false)

theorem moreZeros (n : Nat) : zeros (n+1)=zero++zeros n := by
  rw [zeros,List.replicate_succ]
  rfl

variable (p : Nat) (s : Test)

theorem startAt :
    queue p s (4*0)=high++zeros (2*p+if sourceBit s then 0 else 1) := rfl

theorem waitingAt (n : Nat) (h : n≤2*p) :
    queue p s (4*(n+1))=zeros (2*p-n+if sourceBit s then 0 else 1)++long := by
  induction n with
  | zero => exact progress (opening p s) _ (startAt p s)
  | succ n ih =>
    have g := ih (by omega)
    rw [show 2*p-n+(if sourceBit s then 0 else 1)=
      2*p-n.succ+(if sourceBit s then 0 else 1)+1 by omega,moreZeros,List.append_assoc] at g
    simpa only [List.append_nil] using progress
      (waiting p s (n+1) (by omega) (by unfold date;omega)) _ g

theorem arrival : queue p s (4*date p)=
    zeros (if sourceBit s then 0 else 1)++long := by
  simpa only [Nat.sub_self,Nat.zero_add] using waitingAt p s (2*p) (by omega)

theorem quiet (n : Nat) :
    queue p (clean false) (4*(date p+n))=if n%2=0 then zero++long else long := by
  induction n with
  | zero => exact arrival p (clean false)
  | succ n ih =>
    by_cases h : n%2=0
    · rw [if_pos h] at ih
      rw [if_neg (by omega)]
      simpa only [List.append_nil] using progress
        (quietOdd p _ (by omega) (by unfold date;omega)) _ ih
    rw [if_neg h] at ih
    rw [if_pos (by omega)]
    exact progress (quietEven p (date p+n) (by omega) (by unfold date;omega)) zero ih

theorem afterLaunch (u : sourceBit s=true) :
    queue p s (4*(date p+1))=zero++launch s := by
  have h := arrival p s
  rw [u] at h
  exact progress (launched p s u) zero h

theorem firstReturn (u : sourceBit s=true) :
    queue p s (4*(date p+2))=launch s := by
  simpa only [List.append_nil] using progress (passed p s u) _ (afterLaunch p s u)

end Rule30.CyclicScan.HornRepair
