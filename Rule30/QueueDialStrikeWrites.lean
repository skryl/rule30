import Rule30.QueueDialStrikeResult

/-! The physical decision follows at least n+2 nonempty appends on both branches. The number and chronology follow from the real first generated tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

def writes (x : Word) : Nat → Nat
  | 0 => 0
  | k+1 => writes x k+((Flare.Focus.Path.state Copper.Pad.program x k).tape.headD false).toNat

private theorem cost (x : CTS.Config Copper.Pad.program) (h : ¬CTS.halted x) :
    (CTS.next x).tape.length+1≤x.tape.length+2*(x.tape.headD false).toNat := by
  cases x with
  | mk f v =>
    cases v with
    | nil => exact False.elim (h rfl)
    | cons a v =>
      cases a
      · simp [CTS.next]
      simp [CTS.next,Copper.Pad.program]
      split <;> simp <;> omega

theorem bounded (x : Word) (i : Nat) (l : live Copper.Pad.program x i) :
    (Flare.Focus.Path.state Copper.Pad.program x i).tape.length+i≤x.length+2*writes x i := by
  induction i with
  | zero => simp [Flare.Focus.Path.state,iterateSource,CTS.initial,writes]
  | succ i ih =>
    have h := ih (fun k p => l k (by omega))
    have f := cost (Flare.Focus.Path.state Copper.Pad.program x i) (l i (by omega))
    rw [successor,writes];omega

variable (w : Word) (b : Bool)
theorem count : w.length+2≤writes (Frontier.data w b) (Frontier.length w.length) := by
  have e := Frontier.geometry w.length
  have l := bounded (Frontier.data w b) (Frontier.length w.length)
    (fun i h => Frontier.alive w b i (by omega))
  rw [←Frontier.current,Frontier.generated,Frontier.size] at l
  change (Parity.produced w b).length+_≤_ at l
  rw [Parity.lengthProduced,Parity.size] at l
  omega

theorem earlier :
    Frontier.Uniform.instant w b (Frontier.length w.length)<pick w.length := by
  have f := Frontier.geometry w.length
  have u := (Frontier.Uniform.priced w b (Frontier.length w.length) (Or.inr (by omega))).2.1
  rw [Frontier.generated] at u
  change Frontier.Uniform.epoch w.length+_=age (Frontier.length w.length) (Parity.produced w b) at u
  let k := Frontier.length w.length
  let v := Parity.produced w b
  have z : k+v.length=Frontier.command w.length := by
    unfold k v
    rw [Parity.lengthProduced,Parity.size];omega
  have g : age k v≤4*Frontier.power w.length+2^k := by
    have t := (Binary.bounds v).2
    rw [Nat.pow_succ] at t
    have p := Nat.mul_le_mul_left (2^k) (show 2*Binary.body v+5≤2^v.length*4+1 by omega)
    rw [Nat.mul_add _ (2^v.length*4) 1,←Nat.mul_assoc,←Nat.pow_add,z,Nat.mul_one,Nat.mul_comm _ 4] at p
    exact p
  have s : 2^k≤Frontier.power w.length := Nat.pow_le_pow_right (by decide) (by omega)
  have t := priced w.length
  have y : 0<Frontier.power w.length := Nat.two_pow_pos _
  change Frontier.Uniform.epoch w.length+_=age k v at u
  omega

theorem both :
    let k := Frontier.length w.length
    w.length+2≤writes (Frontier.data w b) k ∧ Frontier.Uniform.instant w b k<pick w.length ∧
      (Frontier.current w b k).tape=Parity.produced w b :=
  ⟨count ..,earlier ..,by rw [Frontier.generated];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
