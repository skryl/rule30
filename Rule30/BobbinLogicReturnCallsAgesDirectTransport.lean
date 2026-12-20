import Rule30.BobbinLogicReturnCallsAgesDirectDecode

/-! The normalized result of a single sweep is a congruence on
complete controller tables, even through changes of stacks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program)
set_option Elab.async false

def Like (c d : Program) := Same c.middle d.middle ∧ Same c.last d.last

variable {a b c d t v : Program} {q : Nat} {n : Tail.Direct.Mode → Nat}
  {f g : Tail.Direct.Mode → Program} {e : Bool} {w : Bool → Word}

theorem Works.replace (h : Works q n c f) (l : Like a c) (m : ∀i,Like (g i) (f i)) :
    Works q n a g := fun i =>
  ⟨(h i).1.replace l.1 (m i).1,(h i).2.replace l.2 (m i).2⟩

theorem Echoes.replace (h : Echoes c t) (l : Like a c) (m : Like b t) : Echoes a b := by
  refine Works.replace h l ?_
  intro i
  cases i with
  | none => exact ⟨Same.refl _,m.1.join m.2⟩
  | some i => exact ⟨l.1.join (Same.refl _),l.2⟩

theorem Valid.replace {f g : Bool → Program} (h : Valid e w c f t) (l : Like a c)
    (m : ∀i,Like (g i) (f i)) (r : Like b t) : Valid e w a g b := by
  refine Works.replace h l ?_
  intro i
  cases i with
  | none =>
    cases e
    · exact ⟨Same.refl _,r.1.join r.2⟩
    exact ⟨Same.refl _,Same.refl _⟩
  | some i => exact ⟨(m i).1.join (Same.refl _),(m i).2⟩

def encode (c : Program) : Program := ⟨spell 1 c.middle,spell 3 c.last⟩

theorem encodes (h : Format c) : Like (encode (normalized c)) c :=
  ⟨rewriteAs h.1,rewriteAs h.2⟩

variable {p : CTS.Program} {x y : Tail.Direct.Plan p}

theorem transport (h : Closed x) (a : ∀i e,Like (y.active i e) (x.active i e))
    (b : ∀i,Like (y.moving i) (x.moving i)) : Closed y :=
  fun i => ⟨Echoes.replace (h i).1 (b i) (a i true),fun e =>
    Valid.replace ((h i).2 e) (a i e) (fun _ => a _ _) (b i)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
