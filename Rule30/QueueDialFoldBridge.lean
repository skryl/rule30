import Rule30.QueueDialFoldAlarm

/-! The physical XOR cascade starts after all lifted passes, including
the generation of the parity record. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Flare.Focus.Path (plus)

def cost (d n : Nat) := budget d n-Parity.size n
def stage (d n : Nat) := pad (budget d n)+cost d n

variable (d : Nat) (w : Word) (b : Bool)

theorem sum (n : Nat) : cost d n+Parity.size n=budget d n := by
  apply Nat.sub_add_cancel
  induction d with
  | zero => rw [budget];omega
  | succ d ih => rw [budget];omega

theorem costStep (n : Nat) : cost (d+1) n=width (d+1) n+cost d n := by
  have := sum d n
  have h := sum (d+1) n
  rw [budget] at h
  omega

theorem made :
    iterateSource CTS.next (Copper.Pad.first (layer d w b)) (cost d w.length)=
      Copper.Pad.first (Parity.produced w b) := by
  induction d with
  | zero =>
    rw [cost,budget,Nat.add_sub_cancel,←tall _ _ b,layer]
    exact pass (aligned _ _)
  | succ d ih => rw [costStep,plus,next,ih]

theorem produced :
    current (request d w b) (stage d w.length)=Copper.Pad.first (Parity.produced w b) := by
  change iterateSource CTS.next (Copper.Pad.first (input d w b)) _=_
  rw [stage,plus,entered,made]

theorem leftOver : stage d w.length+Parity.size w.length=k (request d w b) := by
  change _=Frontier.command (label d w).length
  rw [sizeLabel,(Frontier.geometry _).1,stage,Nat.add_assoc,sum,pad]
  omega

theorem limit (j m : Nat) (v : Word) (h : j+v.length=Frontier.command m) :
    Binary.age j v≤5*Frontier.power m := by
  have r : 2*Binary.body v+5≤5*2^v.length := by
    have := (Binary.bounds v).2
    rw [Nat.pow_succ] at this
    have := Nat.two_pow_pos v.length
    omega
  rw [Binary.age,Frontier.power,←h,Nat.pow_add,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ r

def buildAt (q : Request) := Frontier.beginAt q.w q.b-delta q
def release (q : Request) := Frontier.base q.w q.b-delta q

theorem generatedFirst :
    let q := request d w b
    delta q+strobe q (stage d w.length)<Frontier.beginAt q.w q.b := by
  let q := request d w b
  let i := stage d w.length
  have z : i+(Parity.produced w b).length=Frontier.command q.w.length := by
    rw [Parity.lengthProduced];exact leftOver _ _ _
  have g := limit i q.w.length (Parity.produced w b) z
  have e : current q i=Copper.Pad.first (Parity.produced w b) := produced ..
  have l : i+Parity.size w.length=k q := leftOver ..
  have h := elapsedAge q i (fun j u => before q _ (by omega))
  rw [e,←adjusted] at h
  change Frontier.entry q.w q.b+delta q+strobe q i=Binary.age i (Parity.produced w b) at h
  have a := Frontier.startCost q.w q.b
  rw [Frontier.base] at a
  have r := Frontier.smallReady q.w.length
  change delta q+strobe q i<Frontier.beginAt q.w q.b
  omega

theorem schedule :
    let q := request d w b
    strobe q (stage d w.length)<buildAt q ∧
    delta q+buildAt q=Frontier.beginAt q.w q.b ∧
    delta q+release q=Frontier.base q.w q.b ∧
    buildAt q+Frontier.ready q.w.length=release q := by
  have g := generatedFirst d w b
  dsimp only at g ⊢
  unfold buildAt release Frontier.base
  omega

theorem cascade (p : Frontier.Route) (i : Int)
    (l : (p (label d w) b).ray≤i) :
    let q := request d w b
    run (start p q) (buildAt q) (point p q (buildAt q) i)=Frontier.train q.w q.b i := by
  let q := request d w b
  have g : delta q+buildAt q=Frontier.beginAt q.w q.b := (schedule d w b).2.1
  change run (start p q) (buildAt q) (point p q (buildAt q) i)=Frontier.train q.w q.b i
  rw [physical,clock,slideAt,g,Frontier.read,Ruler.same (Frontier.retains p q.w q.b) _ _ l,
    Frontier.installed]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
