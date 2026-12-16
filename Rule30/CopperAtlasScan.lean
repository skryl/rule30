import Rule30.CopperAtlasSource

/-! The marker scanner excludes 0110 across record boundaries, between distinct passes, and throughout arbitrary encoded inner data. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
open Flag (State scan scanned carries)
open Flag.State
def clean (q : State) := q=init ∨ q=one
def safe (q : State) := clean q ∨ q=two

theorem clean.ne {q : State} (h : clean q) : q≠bad := by rcases h with rfl|rfl <;> decide
theorem safe.ne {q : State} (h : safe q) : q≠bad := by rcases h with h|rfl;exact h.ne;decide

theorem kept {f : Bool → Word} {g : State → Prop}
    (m : ∀ b q, g q → g (scan q (f b))) (w : Word) (q : State) (h : g q) :
    g (scan q (blocks f w)) := by
  induction w generalizing q with
  | nil => rw [blocks,scan];exact h
  | cons b w ih => rw [blocks,scanned];exact ih _ (m b q h)

theorem zerosOne (m : Nat) : scan one (zeros m)=one := by
  induction m with
  | zero => rfl
  | succ m ih => rw [zeros,List.replicate_succ,scan];exact ih

theorem zerosSafe (m : Nat) (q : State) (h : safe q) (r : 0<m) :
    scan q (zeros m)=one := by
  cases m with
  | zero => contradiction
  | succ m =>
    rw [zeros,List.replicate_succ]
    rcases h with (rfl|rfl)|rfl <;> exact zerosOne m

theorem zerosClean (m : Nat) (q : State) (h : clean q) :
    clean (scan q (zeros m)) := by
  cases m with
  | zero => rw [zeros,List.replicate_zero,scan];exact h
  | succ m => exact .inr (zerosSafe _ _ (.inl h) (by omega))

theorem isolated (n : Nat) (q : State) (h : clean q) (r : 0<n) :
    scan q (true::zeros n)=one := by
  rcases h with rfl|rfl
  · exact zerosSafe _ init (.inl (.inl rfl)) r
  exact zerosSafe _ two (.inr rfl) r

theorem alone (n j : Nat) (q : State) (h : clean q) (r : j+1<n) :
    scan q (mark n j)=one := by
  rw [mark,scanned,isolated _ _ (zerosClean j _ h) (by omega)]

theorem laterAlone (n j : Nat) (q : State) (h : safe q) (v : 0<j) (r : j+1<n) :
    scan q (mark n j)=one := by
  rw [mark,scanned,zerosSafe _ _ h v,isolated _ _ (.inr rfl) (by omega)]

variable (p : Program) (w : Word) (q : State)

theorem literalClean (h : clean q) :
    clean (scan q (blocks (literal p) w)) := by
  refine kept (g:=clean) ?_ w q h
  intro b u g
  unfold literal
  exact .inr (alone _ _ _ g (by have := large p;cases b <;> simp [Bool.toNat] <;> omega))

theorem firstClean (h : clean q) :
    clean (scan q (blocks (first p) w)) := by
  refine kept (g:=clean) ?_ w q h
  intro b u g
  unfold first
  exact .inr (alone _ _ _ g (by have := large p;cases b <;> simp [Bool.toNat] <;> omega))

theorem secondClean (h : clean q) :
    clean (scan q (blocks (second p) w)) := by
  refine kept (g:=clean) ?_ w q h
  intro b u g
  unfold second
  exact .inr (alone _ _ _ g (by have := large p;cases b <;> simp [Bool.toNat] <;> omega))

theorem firstSafe (h : safe q) : safe (scan q (blocks (first p) w)) := by
  refine kept (g:=safe) ?_ w q h
  intro b u g
  unfold first
  exact .inl (.inr (laterAlone _ _ _ g (by omega)
    (by have := large p;cases b <;> simp [Bool.toNat] <;> omega)))

theorem encodeClean (h : clean q) : clean (scan q (encode w)) := by
  refine kept (f:=symbol) (g:=clean) ?_ w q h
  intro b u g
  cases b <;> rcases g with rfl|rfl <;> exact .inr rfl

theorem inputSafe (a b : Bool) :
    safe (scan init (input p w a b++blocks (first p) w)) := by
  rw [input,scanned,scanned]
  apply firstSafe
  rcases literalClean p w init (.inl rfl) with h|h <;> rw [h] <;>
    cases a <;> cases b <;> simp [tag,scan,safe,clean]

theorem batchClean :
    clean (scan init (batch p w true true)) := by
  rw [batch,scanned]
  rcases firstClean p w init (.inl rfl) with h|h <;> rw [h] <;> exact .inr rfl

end Rule30.Copper.Atlas
