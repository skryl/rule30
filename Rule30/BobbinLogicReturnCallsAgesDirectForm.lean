import Rule30.BobbinLogicReturnCallsAgesDirectCycle

/-! Normal forms of the two halves of a direct program. All middle
words start with the same displacement, and so do all terminal words.
Their lists of first-sweep highs therefore suffice in any context. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Tail (Program)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 12000

def root (u : Tape) := (send 0 u).write
def image (u : Tape) := (send 0 u).ones
def spell (p : Digit) (w : Tape) := Fifo.middle (steer 0 p w)

theorem spells (p : Digit) (w : Tape) : send 0 (spell p w)=⟨p,w⟩ := by
  rw [spell,step2,chosen]

theorem translate (p : Digit) (u : Tape) :
    send p u=⟨p+root u,Normal.move p (image u)⟩ :=
  state (Action.translate u p) (Normal.uniform u p)

theorem opposite (p q : Digit) (g : p+q=0) (u : Tape) :
    Normal.move p (Normal.move q u)=u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have r := (show ∀a b i : Digit,a+b=0 → a+(b+i)=i by decide) p q i g
    change (p+(q+i))::Normal.move p (Normal.move q u)=i::u
    rw [r,ih]

variable {a b c d s u v : Tape} {i : Digit}

theorem rewriteAs (h : root a=i) : Same (spell i (image a)) a := by
  unfold Same
  rw [spells]
  exact state h.symm rfl

theorem Same.refl (u : Tape) : Same u u := rfl
theorem Same.flip (h : Same u v) : Same v u := Eq.symm h
theorem Same.thenEq (h : Same a b) (k : Same b c) : Same a c := Eq.trans h k
theorem Same.value (h : Same a b) : image a=image b := congrArg State.ones h

theorem Same.under (h : Same a b) (s : Tape) : Same (below a s) (below b s) := by
  cases s with
  | nil => exact h
  | cons p s => rw [below,below,h.every];rfl

theorem SendsTo.replace (h : SendsTo s a u b) (g : Same c a) (f : Same d b) :
    SendsTo s c u d :=
  ⟨(Normal.same g s).trans h.1,((g.under s).thenEq h.2).thenEq f.flip⟩

def Format (c : Program) := root c.middle=1 ∧ root c.last=3

theorem format {q : Nat} {n : Tail.Direct.Mode → Nat} {c : Program}
    {f : Tail.Direct.Mode → Program} (h : Works q n c f) : Format c := by
  have g := h (some true)
  have a : (send 0 c.middle).write=1 := (List.cons.inj g.1.1).1
  have b : (send 1 c.last).write=4 := (List.cons.inj g.2.1).1
  rw [Action.translate] at b
  exact ⟨a,(show ∀i : Digit,1+i=4 → i=3 by decide) _ b⟩

theorem appends (h : root u=1) (n : Nat) :
    image (u++Reel.ticks 2 n)=image u++Reel.ticks 2 n := by
  have z : (send 1 (Reel.ticks 2 n)).ones=Reel.ticks 2 n :=
    (Reel.copies (Tail.fixed 1) n).2
  unfold root at h
  rw [image,send.append,h]
  exact congrArg (fun x => image u++x) z

def mix (c : Program) := image c.middle ++ Normal.move 1 (image c.last)

theorem joined {c : Program} (h : Format c) :
    send 0 (c.middle++c.last)=⟨4,mix c⟩ := by
  have a : (send 0 c.middle).write=1 := h.1
  rw [send.append,a,translate 1 c.last,h.2];rfl

theorem inserted {c : Program} (h : Format c) :
    send 0 (c.middle++[2]++c.last)=
      ⟨4,image c.middle++[2]++Normal.move 1 (image c.last)⟩ := by
  have a : (send 0 c.middle).write=1 := h.1
  rw [send.append,send.append,a]
  change pre (image c.middle++[2]) (send 1 c.last)=_
  rw [translate 1 c.last,h.2];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
