import Rule30.ForwardLoomToggleResult

/-! Pull the desired packet mask back through any fixed sequence
of leftward and stationary moves. For every earlier tick the plate
is intact at the next command cut. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite incoming)
open Center.Masks (repeatBlock repeat_bit)
open Center.Reverse (word short)

inductive State where
  | first | second | third
  deriving DecidableEq, Repr

def mask : State → Nat
  | .first => Toggle.profile false 0
  | .second => Toggle.profile true 0
  | .third => 2^429

def Packet (x : Row) (n : Nat) (b : State) :=
  Band x (atSite n) 124 10 (mask b)

def Holds (b : State) (z : Nat) :=
  match b with
  | .first => z=49 ∨ z=817
  | .second => z=609
  | .third => z=429

set_option exponentiation.threshold 512 in
theorem Packet.read {x : Row} {n : Nat} {b : State} (h : Packet x n b) :
    Holds b (word x (atSite n) 10) := by
  cases b
  · exact Toggle.Packet.read (show Toggle.Packet x n false from h)
  · exact Toggle.Packet.read (show Toggle.Packet x n true from h)
  have f := h.2
  rw [mask,Nat.testBit_two_pow,decide_eq_true_eq] at f
  exact f.symm

theorem Packet.tag {x : Row} {n : Nat} {b : State} (h : Packet x n b) :
    x (atSite n+4)=decide (b=.first) ∧ x (atSite n+2)=decide (b=.third) := by
  rw [←show (word x (atSite n) 10).testBit 4=x (atSite n+4) from Center.word_bit _ _ (by decide),
      ←show (word x (atSite n) 10).testBit 2=x (atSite n+2) from Center.word_bit _ _ (by decide)]
  have f := h.read
  cases b <;> rw [Holds] at f
  · rcases f with g|g <;> rw [g] <;> decide
  · rw [f];decide
  rw [f];decide

def drift (f : Nat) : Nat → Int
  | 0 => 0
  | u+1 => drift f u + back (f.testBit u)

def phaseAt (f u : Nat) : Int := 124-39*↑u+drift f u

def preimage (w f : Nat) (b : State) : Nat → Nat
  | 0 => repeatBlock 1024 (mask b) (w-10)
  | u+1 =>
    let p := phaseAt f (u+1)
    let z := preimage w f b u
    if f.testBit u then incoming w p z
    else admissible w p &&& Center.Masks.pre w (bit (p-1)) z

def Clear (x : Row) (a : Int) (u : Nat) := ∀ s<u, ∀ i≤a,
  run x s i=bit (124-39*↑(u-s:Nat)+(i-a))

variable {x : Row} {w f n u : Nat} {b : State}

theorem positive (q : f.testBit 0=true) (u : Nat) : 1≤drift f (u+1) := by
  induction u with
  | zero => rw [drift,drift,q];decide
  | succ u ih =>
    rw [drift,back]
    split <;> omega

theorem advance (hw : 10≤w) (u : Nat) (b : State) (f : Nat) :
    Valid (phaseAt f (u+1)) (f.testBit u) w (preimage w f b (u+1)) (preimage w f b u) := by
  apply Toggle.proof (by omega)
  rw [preimage,Toggle.check]
  cases f.testBit u <;> simp

theorem receive (hw : 10≤w)
    (h : Band x (atSite n) 124 w (preimage w f b 0)) : Packet x n b := by
  refine ⟨h.1,?_⟩
  have e := h.2
  rw [preimage,repeat_bit,Bool.and_eq_true,
    show 1024=2^10 by decide,Register.clip _ _ hw] at e
  exact e.2

theorem execute (hw : 10≤w) (q : f.testBit 0=true)
    (h : Band x (atSite n+drift f u) (phaseAt f u) w (preimage w f b u)) :
    Packet (run x u) n b ∧ Clear x (atSite n) u := by
  induction u generalizing x with
  | zero =>
    rw [drift,Int.add_zero] at h
    exact ⟨receive hw h,fun s hs => False.elim (by omega)⟩
  | succ u ih =>
    have a := h.next (advance hw u b f)
    rw [show atSite n+drift f (u+1)-back (f.testBit u)=atSite n+drift f u by
      rw [drift];omega,show phaseAt f (u+1)+39-back (f.testBit u)=phaseAt f u by
      dsimp only [phaseAt];rw [drift];omega] at a
    obtain ⟨p,r⟩ := ih a
    refine ⟨?_,?_⟩
    · rw [Nat.add_comm,run_add]
      exact p
    intro s hs i hi
    cases s with
    | zero =>
      rw [run,h.1 _ (by have := positive q u;omega)]
      apply same
      dsimp [phaseAt]
      omega
    | succ s =>
      rw [show u+1-(s+1)=u-s by omega,Nat.add_comm s 1,run_add]
      exact r _ (by omega) _ hi

end Rule30.ForwardLoom.Switch
