import Rule30.CopperGuardBeaconPair

/-!
An extra neutral marker one precedes every source symbol
and one more follows the last. The even rules discard markers.
The odd rules append the marked encoding of their data.
Every source halt, even on empty input, follows a marker one.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Config Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live successor)

def bars : Word → Word
  | [] => []
  | b::v => b::true::bars v

def table (p : Program) : Program :=
  ⟨2*p.size,by have := p.positive;omega,fun i =>
    if i.val%2=0 then [] else bars (p.rules ⟨i.val/2,by have := i.isLt;omega⟩)⟩

def line (w : Word) := true::bars w

def front {p : Program} (s : Config p) : Config (table p) :=
  ⟨GuardSentinel.origin (p:=p) s.phase,line s.tape⟩

def data {p : Program} (s : Config p) : Config (table p) :=
  ⟨GuardSentinel.active (p:=p) s.phase,bars s.tape⟩

theorem joined (u v : Word) : bars (u++v)=bars u++bars v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,bars,bars,ih];rfl

theorem haltedData {p : Program} (s : Config p) : halted (data s) ↔ halted s := by
  change bars s.tape=[] ↔ s.tape=[]
  cases s.tape
  · simp [bars]
  simp [bars]

theorem dropMark {p : Program} (s : Config p) : CTS.next (front s)=data s := by
  have h : (table p).rules (GuardSentinel.origin (p:=p) s.phase)=[] := by
    simp [table,GuardSentinel.origin]
  simp only [front,line,CTS.next,if_true,h,List.append_nil,data]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (GuardSentinel.active (p:=p) s.phase).isLt

theorem appendant {p : Program} (j : Fin p.size) :
    (table p).rules (GuardSentinel.active (p:=p) j)=bars (p.rules j) := by
  change (if (2*j.val+1)%2=0 then [] else bars (p.rules ⟨(2*j.val+1)/2,_⟩))=_
  rw [if_neg (by omega)]
  apply congrArg bars
  apply congrArg p.rules
  apply Fin.ext
  change (2*j.val+1)/2=j.val
  omega

theorem runData {p : Program} (s : Config p) (h : ¬halted s) :
    CTS.next (data s)=front (CTS.next s) := by
  cases s with
  | mk j w =>
    cases w with
    | nil => exact False.elim (h rfl)
    | cons b v =>
      have e : ((GuardSentinel.active (p:=p) j).val+1)%(table p).size=2*((j.val+1)%p.size) := by
        change (2*j.val+1+1)%(2*p.size)=_
        rw [show 2*j.val+1+1=2*(j.val+1) by omega,Nat.mul_mod_mul_left]
      cases b <;> simp [CTS.next,front,data,line,bars,joined,appendant,e,GuardSentinel.origin]

variable (p : Program) (w : Word)

theorem even (i : Nat) (h : live p w i) :
    state (table p) (line w) (2*i)=front (state p w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,successor _ _ (2*i+1),successor,ih (fun j e => h j (by omega)),
      dropMark,runData _ (h _ (Nat.lt_succ_self _)),successor]

theorem odd (i : Nat) (h : live p w i) :
    state (table p) (line w) (2*i+1)=data (state p w i) := by
  rw [successor,even p w i h,dropMark]

theorem liveThrough (i : Nat) (h : live p w i) : live (table p) (line w) (2*i+1) := by
  intro j l
  let k := j/2
  have e : live p w k := fun y g => h y (by unfold k at g;omega)
  rcases show j=2*k ∨ j=2*k+1 by unfold k;omega with a|a
  · rw [a,even _ _ _ e]
    exact List.cons_ne_nil _ _
  rw [a,odd _ _ _ e,haltedData]
  exact h _ (by omega)

end Rule30.Copper.GuardBeacon
