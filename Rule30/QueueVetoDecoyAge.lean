import Rule30.QueueVetoUniformExchange

/-! A true and a false singleton-zero launch at exactly the same
width-dependent time. The empty parse at the predicted next launch
also succeeds on both branches, including the infinite one. -/
namespace Rule30.QueueVeto.Frontier.Uniform.Decoy
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

def signalAt (n : Nat) := launch n+ready n
def emptyAt (n : Nat) := 10*power n-epoch n
def signalSite (n : Nat) := origin n+↑(flight n)
def falseTape : Word := [false]

theorem timing (n : Nat) :
    epoch n+signalAt n=7*power n ∧ epoch n+emptyAt n=10*power n ∧
    signalAt n<emptyAt n ∧ emptyAt n<arrival n := by
  have t : epoch n≤power n := by
    have u := geometry n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := smallReady n
  unfold signalAt emptyAt launch arrival
  omega

theorem site (n : Nat) : signalSite n=↑(signalAt n)-shift n := by
  have h := duration n
  unfold signalSite signalAt shift origin hubAt Copper.port cut
  omega

variable (w : Word) (b : Bool)

theorem zeroAge :
    (clock w b).E+signalAt w.length=age (command w.length) falseTape := by
  change epoch w.length+_=_
  rw [(timing w.length).1,age,←power,show 2*body falseTape+5=7 from rfl,Nat.mul_comm]

theorem emptyAge : (clock w b).E+emptyAt w.length=age (command w.length+1) [] := by
  change epoch w.length+_=_
  rw [(timing w.length).2.1,age,Nat.pow_succ,←power,show 2*body []+5=5 from rfl]
  omega

theorem singleton (k : Nat) (v : Word) :
    let c := clock w b
    parse c 3 (c.row (signalAt w.length)) k v=true ↔ k=command w.length ∧ v=falseTape := by
  have z : falseTape.length≤Queue.Binary.capacity (clock w b) 3 (command w.length) := by
    rw [Queue.Binary.capacity,show (clock w b).E=epoch w.length from rfl,epoch,
      Nat.log2_two_pow,show falseTape.length=1 from rfl]
    omega
  exact (Queue.Binary.parsed _ (zeroAge w b) z k v).trans (and_congr eq_comm Iff.rfl)

theorem empty (k : Nat) (v : Word) :
    let c := clock w b
    parse c 3 (c.row (emptyAt w.length)) k v=true ↔ k=command w.length+1 ∧ v=[] := by
  exact (Queue.Binary.parsed _ (m:=3) (emptyAge w b) (Nat.zero_le _) k v).trans
    (and_congr eq_comm Iff.rfl)

theorem trueSlot :
    instant w b (command w.length)=signalAt w.length ↔ bit w b=false := by
  have h := (generatedAt w b).1
  have z := (timing w.length).1
  have a : 0<power w.length := Nat.two_pow_pos _
  cases q : bit w b <;> rw [q] at h <;> simp at h ⊢ <;> omega

theorem trueEmpty (g : bit w b=false) : instant w b (command w.length+1)=emptyAt w.length := by
  have h := (priced w b (command w.length+1) (Or.inr (Nat.le_refl _))).2.1
  have q : (current w b (command w.length+1)).tape=[] := drain w b g
  rw [q,←emptyAge] at h
  exact Nat.add_left_cancel h

theorem falseSlots (g : bit w b=true) (i : Nat) :
    instant w b i≠signalAt w.length ∧ instant w b i≠emptyAt w.length := by
  have q := ((commandAt w b i (Or.inl g)).2 i _).mpr ⟨rfl,rfl⟩
  constructor
  · intro h
    rw [h] at q
    obtain ⟨rfl,_⟩ := (singleton ..).mp q
    have := (trueSlot w b).mp h
    exact Bool.noConfusion (g.symm.trans this)
  intro h
  rw [h] at q
  exact productive w b g i ((empty ..).mp q).2

end Rule30.QueueVeto.Frontier.Uniform.Decoy
