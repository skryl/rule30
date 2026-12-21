import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayAddress

/-!
Common launch prefix for the two instruction streams. The tally and
padding precede two 240-ray inverters. Neither the prefix wiring nor
its outgoing count uses any data from the continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Setup
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def base (u : Tally.Program α) (k : Nat) := 29+Tally.fee (Tally.code u)+7*k
def wall (u : Tally.Program α) (k : Nat) := 36+Tally.width (Tally.code u)+116*k+480

def aligner (k : Nat) := Input.blocks k++(word++word)
def west (k : Nat) (s : Tape) := tape (Input.blocks k) (block (block s))

def seed (a : α → Bool) (u : Tally.Program α) (k : Nat) (s : Tape) :=
  Rec.concat Finger.header 36 (tape (Weight.layout (Tally.script a (Tally.code u))) (west k s))

theorem span_aligner (k : Nat) : span (aligner k)=116*k+480 := by
  rw [aligner,span_append,Input.span_blocks]
  rfl

theorem start (a : α → Bool) (u : Tally.Program α) (k : Nat) (s : Tape) :
    Future (seed a u k s) 36 (history.reverse++pattern 2) := by
  refine Race.Guard.agree (by decide) (Finger.start []) ?_
  intro i l
  rw [seed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem launch (a : α → Bool) (u : Tally.Program α) (k : Nat) (s : Tape) :
    let x := seed a u k s
    let r := wall u k
    let c := base u k+Tally.total a u
    Distance x r c ∧ Mark (steps x (12*c)) r (prolonged true) ∧ drop x r=s := by
  dsimp only
  have v := Tally.all a u 0
  rw [Nat.zero_add] at v
  obtain ⟨r,h,g⟩ := Weight.whole _ v.safe
  obtain ⟨w,c⟩ := Tally.fixed a (Tally.code u)
  rw [v.count,c,Nat.zero_add] at h
  rw [w,v.next,h] at g
  have d : drop (seed a u k s) 36=tape (Weight.layout (Tally.script a (Tally.code u))) (west k s) :=
    Rec.tail _ _ _
  obtain ⟨t₀,l⟩ := Live.split (start a u k s)
  have t : Weight.State (seed a u k s) 36 1 2 := ⟨t₀,⟨l⟩⟩
  have e := Weight.cross g (by decide) t d
  have f := g.after d
  rw [west] at f
  obtain ⟨v₁,v₂⟩ := Weight.cross (Input.chain k) (by omega) ⟨e.1,e.2⟩ f
  obtain ⟨r,q⟩ := SixPulse.raw (b:=false) (by omega) ⟨v₁,v₂⟩ ((Input.chain _).after f)
  obtain ⟨h₁,h₂⟩ := Weight.cross (reach true) (by omega) r q
  rw [show base u k+Tally.total a u=1+(Tally.fee (Tally.code u)+Tally.total a u)+7*k+14+14 by
    unfold base;omega,wall]
  exact ⟨h₁,h₂,(reach true).after q⟩

theorem rest (a : α → Bool) (u : Tally.Program α) (k : Nat) (s : Tape) :
    drop (steps (seed a u k s) 2) (36+Tally.width (Tally.code u))=
      Switch.load (aligner k) (fillTrace Switch.two s) := by
  have h : Future (seed a u k s) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start a u k s
    rw [e] at f
    exact (Live.split f).1
  have t : trace (steps (seed a u k s) 2) 36 2=Switch.two := h
  have d : west k s=tape (aligner k) s := by
    rw [aligner,tape_append,tape_append]
    rfl
  rw [Rec.split,Repeat.before,t,seed,Rec.tail,Switch.shifted,
      ←(Tally.fixed a (Tally.code u)).1,←Weight.span_layout,Switch.load_tail,d,Switch.shifted]

theorem tail (a : α → Bool) (u : Tally.Program α) (k : Nat) (s : Tape) :
    drop (steps (seed a u k s) 2) (wall u k)=fillTrace Switch.two s := by
  rw [wall,Nat.add_assoc (36+_),Rec.split,rest,←span_aligner,Switch.load_tail]

theorem wire (u : Tally.Program α) (k j : Nat) (l : j<wall u k) :
    ∃q : Pin α,∀a s,steps (seed a u k s) 2 j=Positive.load a q := by
  by_cases r : j<36+Tally.width (Tally.code u)
  · obtain ⟨q,h⟩ := Input.pin u j
    refine ⟨q,fun a s => ?_⟩
    refine Eq.trans ?_ (h a)
    apply Machine.Fixed.tickSame (n:=36+Tally.width (Tally.code u)) _ _ _ r
    intro y hy
    rw [seed,Input.seed,Rec.concat,Rec.concat]
    split
    · rfl
    exact Prime.early _ _ _ _ (by rw [Weight.span_layout,(Tally.fixed a (Tally.code u)).1];omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
  have h (a : α → Bool) (s : Tape) :
      steps (seed a u k s) 2 (36+Tally.width (Tally.code u)+i)=
        Switch.load (aligner k) Switch.zero i :=
    (congrFun (rest a u k s) i).trans (Switch.load_early _ _ _ i (by
      rw [span_aligner];unfold wall at l;omega))
  cases e : Switch.load (aligner k) Switch.zero i
  · exact ⟨.z,fun a s => (h a s).trans e⟩
  exact ⟨.o,fun a s => (h a s).trans e⟩

end Field.Pair.Prime.SixPulse.Command.Setup

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
