import Rule30.TagRelayApexShuttleScan

/-! After loading, every further physical return is a Bobbin pop,
including when the command stream cycles through the input again.
Only renewed X/Y pairs or the absorbing empty state can return to
the loader. Its commands act on them by an ordinary pop. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open ForwardLoom.Bobbin.Fifo (State Digit pop)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000

def Stable (s : State) := s=empty ∨ s=pair false false ∨ s=pair false true ∨
  s=pair true false ∨ s=pair true true
instance (s : State) : Decidable (Stable s) := by unfold Stable;infer_instance

theorem stable_next {s : State} (h : Stable s) : Stable (pop s) := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem permanent {l m r : Nat} (h : Fits l m r) (k : Nat) (d : 18≤k) :
    Stable (pops (output m r) k) := by
  have a : ∀x y : Digit,(x=1 ∨ x=2 ∨ x=4) → (y=1 ∨ y=2) →
      Stable (pops ⟨0,[x,y]⟩ 18) := by decide +kernel
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases b : k+1=18
    · rw [b]
      exact a _ _ h.2.1 h.2.2
    rw [pops]
    exact stable_next (ih (by omega))

theorem recycled (w j : Nat) (u : Bool) (i : Nibble) (a : used 0 i=true)
    (s : Stable (fifo 0 i)) :
    used 0 (act (key w j u) i)=true ∧ fifo 0 (act (key w j u) i)=pop (fifo 0 i) := by
  have e : ∀p : Nibble,used 0 p=true → Stable (fifo 0 p) →
      role p=true ∧ p≠waiting ∧ ¬(p=stored false ∨ p=stored true) ∧
      used 0 (rotate p)=true ∧ fifo 0 (rotate p)=pop (fifo 0 p) := by decide +kernel
  obtain ⟨l,m,n,r⟩ := e i a s
  rw [use_key _ _ _ _ l,move]
  split
  · rw [marker,if_neg m,if_neg n]
    exact r
  exact r

theorem regular (c : Slot) (i : Nibble) (a : used c i=true) :
    used (next c) (act (table c) i)=true ∧
    fifo (next c) (act (table c) i)=pop (fifo c i) := by
  have z := closed c i (sense i) a (Or.inr rfl)
  rw [execute,served _ _ a] at z
  rw [act,selected]
  exact z

def cursor (v : Word) (n : Nat) := slot (n%period v-v.length)

theorem cursor_first (v : Word) : cursor v v.length=0 := by
  rw [cursor,Nat.mod_eq_of_lt (by unfold period;omega),Nat.sub_self]
  rfl

theorem cursor_pre (v : Word) (n : Nat) (h : n%period v<v.length) :
    cursor v n=0 ∧ cursor v (n+1)=0 := by
  rw [cursor,cursor,←Nat.mod_add_mod n (period v) 1]
  rw [Nat.mod_eq_of_lt (show n%period v+1<period v by unfold period at *;omega)]
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h),Nat.sub_eq_zero_of_le h]
  exact ⟨rfl,rfl⟩

theorem cursor_next (v : Word) (n : Nat) (h : v.length≤n%period v) :
    cursor v (n+1)=next (cursor v n) := by
  have q := Nat.mod_lt n (show 0<period v by unfold period;omega)
  rw [cursor,cursor,←Nat.mod_add_mod n (period v) 1]
  by_cases a : n%period v+1=period v
  · rw [a,Nat.mod_self,Nat.zero_sub,
      show n%period v-v.length=17 by unfold period at *;omega]
    rfl
  rw [Nat.mod_eq_of_lt (show n%period v+1<period v by omega),
    show n%period v+1-v.length=n%period v-v.length+1 by omega,next_slot]

theorem continues (v : Word) (z : Nat → Nibble) (s : State)
    (a : used 0 (z v.length)=true ∧ fifo 0 (z v.length)=s)
    (d : ∀n,v.length≤n → z (n+1)=act (jobs v n) (z n))
    (f : ∀k,18≤k → Stable (pops s k)) (k : Nat) :
    used (cursor v (v.length+k)) (z (v.length+k))=true ∧
      fifo (cursor v (v.length+k)) (z (v.length+k))=pops s k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,cursor_first]
    exact a
  | succ k ih =>
    rw [←Nat.add_assoc,d _ (by omega),pops,←ih.2]
    by_cases z : (v.length+k)%period v<v.length
    · have a : 18≤k := by
        by_cases u : k<18
        · rw [Nat.mod_eq_of_lt (by unfold period;omega)] at z
          omega
        omega
      obtain ⟨p,q⟩ := cursor_pre v _ z
      rw [p] at ih
      rw [p,q,jobs,if_pos z]
      exact recycled _ _ _ _ ih.1 (by rw [ih.2];exact f k a)
    rw [cursor_next v _ (by omega),jobs,if_neg z]
    exact regular _ _ ih.1

theorem follows {l m r : Nat} (h : Fits l m r) (k : Nat) :
    let v := records r m l
    let n := v.length+k
    used (cursor v n) (label v n)=true ∧
      fifo (cursor v n) (label v n)=pops (output m r) k :=
  continues _ _ _ (loaded h) (fun n _ => label_step _ n) (permanent h) k

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
