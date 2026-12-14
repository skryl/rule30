import Rule30.WatchHeadEmitterTrial

/-!
A single paired program. With a zero literal and a queue
containing a one, the system never empties. With a one literal
it drains every finite word. On the family 01^(n+1) the input
itself supplies the zero, both output banks recur, and the
number of live queue symbols grows without bound.
-/
namespace Rule30.HeadEmitter.Growth
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Config initial next halted)
open Ruler (frame)

def demo : Book where
  code := fun u i =>
    if u then (if i.val%2=0 then [true,true] else [])
    else (if i.val%2=1 then [true] else [])
  mark := 0
  mask := 5

theorem high (i : Fin 4) : (machine demo true).rules i=[] := by
  decide +revert +kernel

theorem low (i : Fin 4) : true ∈ (machine demo false).rules i := by
  decide +revert +kernel

theorem drain (c : Bool) (v : Config (machine demo c))
    (h : c=true ∨ true∉v.tape) :
    halted (iterateSource next v v.tape.length) := by
  cases v with
  | mk i w =>
    dsimp only at h ⊢
    induction w generalizing i with
    | nil => rfl
    | cons b w ih =>
      have e : c=true ∨ true∉w := by
        rcases h with u|u
        · exact .inl u
        exact .inr fun a => u (List.mem_cons_of_mem _ a)
      let j : Fin (machine demo c).size := ⟨(i.val+1)%4,by change _<4;omega⟩
      have z : next (p:=machine demo c) ⟨i,b::w⟩=⟨j,w⟩ := by
        cases b with
        | false => rfl
        | true =>
          have g : c=true := h.resolve_right (by simp)
          subst c
          change (⟨j,w++(machine demo true).rules i⟩ : Config (machine demo true))=⟨j,w⟩
          rw [high i,List.append_nil]
      rw [List.length_cons,iterateSource,z]
      exact ih j e

theorem keeps (v : Config (machine demo false)) (h : true∈v.tape) :
    true∈(next v).tape := by
  cases v with
  | mk i w =>
    cases w with
    | nil => simp at h
    | cons b w =>
      cases b
      · simpa [next] using h
      simp [next,low i]

theorem persists (v : Config (machine demo false)) (h : true∈v.tape) (n : Nat) :
    true∈(iterateSource next v n).tape := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih => exact ih _ (keeps v h)

theorem criterion (r : Word → Bool) (w : Word) :
    (∃ t,trial (fun x => x 12) ((encoding demo r).row w) t=true) ↔
      r w=true ∨ true∉w := by
  rw [←emptyTape]
  constructor
  · rintro ⟨n,h⟩
    cases e : r w
    · rw [e] at h
      refine .inr fun a => ?_
      have z := persists (initial (machine demo false) w) a n
      rw [show (iterateSource next (initial (machine demo false) w) n).tape=[] from h] at z
      simp at z
    exact .inl rfl
  intro a
  exact ⟨_,drain _ _ a⟩

def rest (n k : Nat) := List.replicate (n+k/2) true
def pile (n k : Nat) := true::rest n k
def word (n : Nat) := false::pile n 0
def plan (n : Nat) := catalog demo (word n)
def flag (k : Nat) := decide (k%2=1)
def amount (k : Nat) := if flag k then 2 else 1

theorem size (n k : Nat) : (pile n k).length=n+1+k/2 := by
  simp [pile,rest];omega

theorem decision (n k : Nat) :
    signal (plan n) (k+1) (pile n k)=flag k := by
  have u : ∀ i : Fin 4,(5:Nat).testBit i.val=decide (i.val%2=0) := by decide
  rw [signal,pile,List.head?_cons,if_pos rfl,flag]
  have v := u ⟨(k+1)%4,by omega⟩
  dsimp only at v
  change (5:Nat).testBit _=_
  rw [v,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

theorem appendant (n k : Nat) :
    output false (plan n) (k+1) (pile n k)=List.replicate (amount k) true := by
  rw [output,HeadRom.emit,bank,decision,Bool.false_xor]
  rw [pile,List.head?_cons,if_pos rfl,amount]
  change demo.code (flag k) ⟨(k+1)%4%4,_⟩=_
  have u : ∀ i : Fin 4,demo.code (decide (i.val%2=0)) i=
      List.replicate (if decide (i.val%2=0) then 2 else 1) true := by decide
  let i : Fin 4 := ⟨(k+1)%4%4,by omega⟩
  have e : flag k=decide (i.val%2=0) := by
    rw [flag,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    unfold i
    dsimp;omega
  simp only [e]
  exact u i

theorem increase (n k : Nat) :
    rest n k++output false (plan n) (k+1) (pile n k)=pile n (k+1) := by
  have a : n+k/2+amount k=n+(k+1)/2+1 := by
    rw [amount,flag];split <;> simp_all <;> omega
  rw [appendant,pile,rest,rest,List.replicate_append_replicate,a,List.replicate_succ]

end Rule30.HeadEmitter.Growth
