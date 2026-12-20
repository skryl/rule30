import Rule30.BobbinRelayBankFourBoard

/-!
A fixed-width sparse program. A single fresh bit can reach any subset
of earlier registers, even when the selected ports are interspersed
with arbitrarily many protected registers.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
set_option Elab.async false

def act (q : Op) (s : State) : State :=
  (s.1 ^^ q.1, q.2.1 ^^ (q.2.2 && s.1))

def code (q : Op) : Nat :=
  0x1b18d98 ^^^ (if q.1 then 0x200 else 0) ^^^
    (if q.2.1 then 0x28000 else 0) ^^^ (if q.2.2 then 0x2080000 else 0)

def literal (q : Op) (i : Nat) :=
  if i=9 then q.1 else if i=15 then !q.2.1 else if i=17 then q.2.1
  else if i=19 ∨ i=25 then q.2.2 else (0x1b18d98:Nat).testBit i

theorem cells (q : Op) (i : Fin 26) :
    (code q).testBit i.val = literal q i.val := by
  rcases q with ⟨a,b,c⟩
  decide +revert +kernel

set_option maxRecDepth 4096 in
theorem valid (q : Op) (s : State) :
    sweep (code q) 26 (incoming s) = incoming (act q s) ∧
    sweep (code q) 26 idle = incoming (act q (false,false)) := by
  rcases q with ⟨a,b,c⟩
  rcases s with ⟨x,y⟩
  decide +revert +kernel

def tile (q : Op) : Tile := ⟨26,code q,act q,(false,false),by decide,valid q⟩
def assemble (w : Tape) : Deck := fun i => tile (w i)

def port (i : Nat) := Deck.port (assemble (fun _ => idOp)) i

theorem fixed (w : Tape) (i : Nat) :
    Deck.port (assemble w) i = port i := Deck.stable (assemble w) (assemble (fun _ => idOp)) (fun _ => rfl) i

theorem recorded (w : Tape) {i N : Nat} (hi : i < N) (u : Fin 26) :
    Deck.program (assemble w) N (port i+u.val) = literal (w i) u.val := by
  rw [← fixed w,Deck.stone _ hi _ (show u.val<26 from u.isLt)]
  exact cells _ _

/-- One input prefix, followed by an identical infinite stream for
every assignment of *all three* bits at each input address. -/
theorem continuation (w v : Tape) (k : Nat) (tail : ∀ i ≥ k, w i=v i) :
    ∀ j, j < 3 ∨ port k ≤ j → Deck.feed (assemble w) j = Deck.feed (assemble v) j := by
  rw [← fixed w]
  exact (Deck.patch (assemble w) (assemble v) k (fun _ => rfl)
    (fun i h => congrArg tile (tail i h))).2

/-- Direct register ray. No Boolean decoding is required. -/
def signal (x : Row) (i n : Nat) := Pulse.cell x (date n) (port i)

def carrier (w : Tape) (i : Nat) : Nat → Bool
  | 0 => false
  | d+1 => carrier w (i+1) d ^^ (w i).1

theorem scan (w : Tape) (i d : Nat) :
    (Deck.scan (assemble w) i d).1 = carrier w i d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Deck.advance _ _ _ rfl,carrier,← ih]
    rfl

def value (w : Tape) (i n : Nat) :=
  (w i).2.1 ^^ ((w i).2.2 && carrier w (i+1) (n-i))

theorem readout (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (h : Deck.read x (assemble w) i n=Deck.answer (assemble w) i n) :
    signal x i n = value w i n := by
  have bit := congrArg Prod.snd h
  simp only [Deck.read,bits,Deck.raw,Deck.answer] at bit
  rw [fixed,show n+1-i=n-i+1 by omega] at bit
  rw [signal,bit,Deck.advance _ _ _ rfl,value,← scan]
  rfl

theorem finite (w : Tape) {i n N : Nat} (le : i ≤ n) (bound : n < N) :
    signal (Deck.program (assemble w) N) i n=value w i n :=
  readout w _ le (Deck.finite _ le bound)

theorem forever (w : Tape) {i n : Nat} (le : i ≤ n) :
    signal (Deck.feed (assemble w)) i n=value w i n :=
  readout w _ le (Deck.forever _ le)

theorem next (w : Tape) (i d : Nat) :
    carrier w i (d+1) = (carrier w i d ^^ (w (i+d)).1) := by
  induction d generalizing i with
  | zero => simp [carrier]
  | succ d ih =>
    rw [carrier.eq_2 w i,carrier.eq_2 w i,ih,show i+1+d=i+(d+1) by omega]
    generalize carrier w (i+1) d = x
    generalize (w (i+(d+1))).1 = y
    generalize (w i).1 = z
    cases x <;> cases y <;> cases z <;> rfl

theorem transition (w : Tape) {i n : Nat} (le : i ≤ n) :
    value w i (n+1) = (value w i n ^^ ((w i).2.2 && (w (n+1)).1)) := by
  rw [value,value,show n+1-i=n-i+1 by omega,next,show i+1+(n-i)=n+1 by omega]
  generalize carrier w (i+1) (n-i) = x
  generalize (w i).2.1 = y
  generalize (w i).2.2 = z
  generalize (w (n+1)).1 = u
  cases x <;> cases y <;> cases z <;> cases u <;> rfl

theorem first (w : Tape) (n : Nat) : value w n n = (w n).2.1 := by
  simp [value,carrier]

theorem write (w : Tape) (n : Nat) :
    let x := Deck.feed (assemble w)
    signal x (n+1) (n+1) = (w (n+1)).2.1 ∧
    ∀ i ≤ n, signal x i (n+1) = (signal x i n ^^ ((w i).2.2 && (w (n+1)).1)) := by
  dsimp only
  refine ⟨(forever w (Nat.le_refl _)).trans (first _ _),fun i hi => ?_⟩
  rw [forever _ (by omega),forever _ hi,transition w hi]

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
