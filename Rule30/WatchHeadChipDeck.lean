import Rule30.WatchHeadChipRoutes

/-! All future cards are carried in the same Rule 30 orbit. The
induction supports arbitrary streams, including infinite ones. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

abbrev Tape := Nat → Card

def rest (s : Tape) : Tape := fun k => s (k+1)
def put (c : Card) (s : Tape) : Tape
  | 0 => c
  | n+1 => s n

def band (x : Row) (j : Int) (p : Nat) (s : Tape) : Nat → Prop
  | 0 => True
  | n+1 => Has x (j-↑(s 0).width) (s 0).width ((s 0).field p) ∧
      band x (j-↑(s 0).width) (p+(s 0).shift) (rest s) n

def Deck (x : Row) (j : Int) (p : Nat) (s : Tape) := ∀ n,band x j p s n

def Live (x : Row) (j : Int) (q : Bool) (s : Tape) := unit q x j ∧ Deck x j 8 s

variable {x : Row} {j : Int} {s : Tape} {p r t : Nat} {q : Bool}

theorem Deck.top (h : Deck x j p s) :
    Has x (j-↑(s 0).width) (s 0).width ((s 0).field p) :=
  (h 1).1

theorem Deck.tail (h : Deck x j p s) :
    Deck x (j-↑(s 0).width) (p+(s 0).shift) (rest s) :=
  fun n => (h (n+1)).2

theorem Deck.phase (h : Deck x j p s) (e : p%15=r%15) : Deck x j r s := by
  intro n
  induction n generalizing j p r s with
  | zero => trivial
  | succ n ih =>
    rw [band,←Card.samePhase _ e]
    exact ⟨h.top,ih h.tail (by omega)⟩

theorem Deck.wait (h : Deck x j p s) (a : Rail x j p) :
    Deck (frame x 1) j (p+1) s := by
  intro n
  induction n generalizing j p s with
  | zero => trivial
  | succ n ih =>
    rw [band,show p+1+(s 0).shift=p+(s 0).shift+1 by omega]
    exact ⟨waitOne h.top (by rw [Int.sub_add_cancel];exact a),ih h.tail (presentRail h.top)⟩

theorem Deck.through (h : Deck x j p s) (u : Quiet x j p t) :
    Deck (frame x t) j (p+t) s := by
  induction t with
  | zero => rw [origin,Nat.add_zero];exact h
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    exact (ih (fun k l => u k (by omega))).wait (u _ (by omega))

theorem Live.raw (h : Live x j q s) : x (j+3)=q := h.1.raw

theorem Live.transfer (h : Live x j q s) :
    Quiet x (j-↑(s 0).width) (8+(s 0).shift) ((s 0).duration q) ∧
    unit ((s 0).act q) (frame x ((s 0).duration q)) (j-↑(s 0).width) :=
  crossing (s 0) q h.2.top (by rw [Int.sub_add_cancel];exact h.1)

theorem Live.fresh (h : Live x j q s) (l : t≤(s 0).duration q) :
    Deck (frame x t) (j-↑(s 0).width) (8+(s 0).shift+t) (rest s) :=
  h.2.tail.through (fun k a => h.transfer.1 k (by omega))

theorem Live.step (h : Live x j q s) :
    Live (frame x ((s 0).duration q)) (j-↑(s 0).width) ((s 0).act q) (rest s) :=
  ⟨h.transfer.2,(h.fresh (Nat.le_refl _)).phase ((s 0).strobe q)⟩

theorem Live.pop {c : Card} (h : Live x j q (put c s)) :
    Live (frame x (c.duration q)) (j-↑c.width) (c.act q) s := h.step

end Rule30.HeadChip
