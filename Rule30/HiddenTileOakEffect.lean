import Rule30.HiddenTileOakParity

/-! If an earlier generated launch is occupied, a single veto
there or at its writer reverses the final decision. No extra
triples appear on the modified history. -/
namespace Rule30.HiddenTile.Oak
open Ash (period)

def runWord (w : List Bool) := start (script w)
def struck (w : List Bool) (s : Bool) (k i : Nat) := updated (script w) s k (i+1)
def three (x : Row) (i : Nat) := marked x i ∧ marked x (i+1) ∧ marked x (i+2)

variable {w : List Bool} {i k d j : Nat} {s : Bool}

theorem dual (w : List Bool) (h : i≤2*w.length+2) (b : Bool) :
    (script w i).use (!b)=(!((script w i).use b)) := by
  rw [script]
  split
  · rw [toggle_use,toggle_use,Bool.not_xor]
  rw [toggle_use,toggle_use,Bool.not_xor]

theorem validEdit (w : List Bool) (s : Bool) (k : Nat) :
    Valid w (updated (script w) s k) := by
  intro i
  rw [updated]
  split
  · exact .inr rfl
  exact .inl rfl

theorem reversed (a : replies w s k=true) (l : k≤i) (h : i≤2*w.length+2) :
    struck w s k i=(!replies w s i) := by
  induction i with
  | zero =>
    rw [show k=0 by omega] at a ⊢
    rw [a,struck,updated,if_pos rfl]
    rfl
  | succ i ih =>
    by_cases e : i+1=k
    · rw [e,a,struck,updated,if_pos rfl]
      rfl
    have b := ih (by omega) (by omega)
    rw [struck,replies] at b
    rw [struck,updated,if_neg e,b,dual w h]
    rfl

theorem reversedTest (a : replies w s k=true) (l : k≤2*w.length) (i : Nat) :
    triple (struck w s k) i ↔ i=2*w.length ∧ key w s=true := by
  have f : struck w s k (2*w.length)=key w s := by
    rw [reversed a l (by omega),replies,state,reversal w (by omega) (by omega),
      computed,Bool.not_not]
  constructor
  · intro q
    have h := (validEdit w s k).only q
    exact ⟨h,by rw [←f,←h];exact q.1⟩
  rintro ⟨rfl,h⟩
  have p := f.trans h
  have b : struck w s k (2*w.length+1)=true := by
    rw [struck,updated,if_neg (by omega),hold w (by omega) (by omega)]
    exact p
  exact ⟨p,b,by rw [struck,updated,if_neg (by omega),hold w (by omega) (by omega)];exact b⟩

theorem traced (w : List Bool) (s : Bool) : Signals (run (runWord w s)) (replies w s) := by
  have g := loaded (script w) s
  have p := g.1.signals
  rw [g.2] at p
  exact p

theorem fired (w : List Bool) (s : Bool) (i : Nat) :
    marked (runWord w s) i ↔ replies w s i=true := by
  have g := loaded (script w) s
  rw [runWord,g.1.event,g.2]
  rfl

theorem decided (w : List Bool) (s : Bool) (i : Nat) :
    three (runWord w s) i ↔ i=2*w.length ∧ key w s=false := by
  rw [three,fired,fired,fired]
  exact test w s i

theorem parity (w : List Bool) :
    (∃i,three (runWord w true) i) ↔ w.count true%2=1 := by
  simp only [decided,odd]
  simp

theorem decides (h : marked (runWord w s) k) (l : k≤2*w.length) (c : Strike d j) :
    Signals (edit (runWord w s) k d j) (struck w s k) ∧
    (∀i,triple (struck w s k) i ↔ i=2*w.length ∧ key w s=true) ∧
    ((∃i,triple (struck w s k) i) ↔ ¬∃i,three (runWord w s) i) ∧
    ∀i,k<i → Spruce.Window (window (edit (runWord w s) k d j (period*i))) (struck w s k i) := by
  have a := (fired w s k).mp h
  have g := loaded (script w) s
  refine ⟨?_,reversedTest a l,?_,?_⟩
  · have v := g.1.veto h c
    rw [g.2] at v
    exact v
  · simp only [reversedTest a l,decided]
    simp
  intro i p
  have v := g.1.later h c p
  rw [g.2] at v
  exact v

end Rule30.HiddenTile.Oak
