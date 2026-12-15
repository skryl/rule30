import Rule30.HiddenTileOakReply

/-! A menu with two lookups per symbol and a closing test. Every
pair has a physical reversal. The other card is chosen by the
literal symbol. Three consecutive generated marks are impossible
until the closing test. -/
namespace Rule30.HiddenTile.Oak
open Difference.Pivot.Port (Card)
open Ash (period)

def script (w : List Bool) : Menu := fun i =>
  if i≤2*w.length then toggle (if i%2=0 then true else !(w[i/2]?.getD false))
  else if i≤2*w.length+2 then toggle false else ⟨false,false⟩

def key (w : List Bool) (s : Bool) := w.foldl Bool.xor s
def replies (w : List Bool) (s : Bool) (i : Nat) := state (script w) s (i+1)
def triple (b : Nat → Bool) (i : Nat) := b i=true ∧ b (i+1)=true ∧ b (i+2)=true
def Valid (w : List Bool) (v : Nat → Bool) :=
  ∀ i,v (i+1)=(script w i).use (v i) ∨ v (i+1)=false

variable {w : List Bool} {k i : Nat} {s : Bool} {v : Nat → Bool}

theorem repeats (w : List Bool) : Repeats (script w) (2*w.length+3) 1 := by
  refine ⟨by decide,?_⟩
  intro i h
  rw [script,script,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem reversal (w : List Bool) (l : i≤2*w.length) (e : i%2=0) (b : Bool) :
    (script w i).use b=(!b) := by
  rw [script,if_pos l,if_pos e,toggle_use]
  simp

theorem second (w : List Bool) (l : i<w.length) (b : Bool) :
    (script w (2*i+1)).use b=(b ^^ !w[i]) := by
  rw [script,if_pos (by omega),if_neg (by omega),toggle_use,show (2*i+1)/2=i by omega,
    List.getElem?_eq_getElem l,Option.getD_some]

theorem hold (w : List Bool) (l : 2*w.length<i) (h : i≤2*w.length+2) (b : Bool) :
    (script w i).use b=b := by
  rw [script,if_neg (by omega),if_pos h,toggle_use,Bool.xor_false]

theorem erase (w : List Bool) (l : 2*w.length+2<i) (b : Bool) :
    (script w i).use b=false := by
  rw [script,if_neg (by omega),if_neg (by omega)]
  cases b <;> rfl

theorem paired (w : List Bool) (l : i<w.length) (s : Bool) :
    state (script w) s (2*(i+1))=(state (script w) s (2*i) ^^ w[i]) := by
  rw [show 2*(i+1)=2*i+1+1 by omega,state,second w l,state,reversal w (by omega) (by omega),
    Bool.not_xor,Bool.xor_not,Bool.not_not]

theorem partialKey (w : List Bool) (l : i≤w.length) (s : Bool) :
    state (script w) s (2*i)=key (w.take i) s := by
  induction i with
  | zero => simp [state,key]
  | succ i ih =>
    rw [paired w l,ih (by omega),List.take_succ_eq_append_getElem l,key,key,List.foldl_append]
    rfl

theorem computed (w : List Bool) (s : Bool) : state (script w) s (2*w.length)=key w s := by
  rw [partialKey w (by omega),List.take_length]

theorem odd (w : List Bool) (s : Bool) :
    key w s=(s ^^ decide (w.count true%2=1)) := by
  induction w generalizing s with
  | nil => simp [key]
  | cons b w ih =>
    change key w (s ^^ b)=_
    rw [ih,List.count_cons]
    cases b
    · simp
    rw [if_pos (by decide)]
    by_cases u : w.count true%2=1
    · rw [decide_eq_true u,decide_eq_false (by omega)]
      simp
    rw [decide_eq_false u,decide_eq_true (by omega)]
    simp

theorem Valid.block (p : Valid w v) (a : v i=true) (b : v (i+1)=true)
    (h : i≤2*w.length) : i%2≠0 := by
  intro e
  have q := p i
  rw [a,b,reversal w h e] at q
  simp at q

theorem Valid.only (p : Valid w v) (t : triple (fun i => v (i+1)) i) : i=2*w.length := by
  obtain ⟨a,b,c⟩ := t
  by_cases l : i<2*w.length
  · have e := p.block a b (by omega)
    have f := p.block b c (by omega)
    omega
  by_cases h : 2*w.length<i
  · have q := p (i+2)
    dsimp only at c
    rw [c,erase w (by omega)] at q
    simp at q
  omega

theorem valid (w : List Bool) (s : Bool) : Valid w (state (script w) s) :=
  fun _ => .inl rfl

theorem test (w : List Bool) (s : Bool) (i : Nat) :
    triple (replies w s) i ↔ i=2*w.length ∧ key w s=false := by
  constructor
  · intro q
    have e := (valid w s).only q
    refine ⟨e,?_⟩
    have h := q.1
    rw [replies,e,state,reversal w (by omega) (by omega),computed] at h
    simpa using h
  rintro ⟨rfl,e⟩
  have a : replies w s (2*w.length)=true := by
    rw [replies,state,reversal w (by omega) (by omega),computed,e]
    rfl
  have b : replies w s (2*w.length+1)=true := by
    rw [replies,state,hold w (by omega) (by omega)]
    exact a
  exact ⟨a,b,by rw [replies,state,hold w (by omega) (by omega)];exact b⟩

end Rule30.HiddenTile.Oak
