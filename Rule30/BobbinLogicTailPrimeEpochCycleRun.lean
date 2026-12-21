import Rule30.BobbinLogicTailPrimeEpochCycle

/-!
Install a phase and arbitrary data once. Each command advances both
the phase and the data on the ordinary orbit. In particular the seed
itself executes this cycle when its original suffix is used.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y : Row} {s : Tape} {r p k i : Nat}

def assemble (x : Row) (r : Nat) (s : Tape) : Row := fun z =>
  if -↑r≤z then x z else s ((-z).toNat-(r+1))

def install (x : Row) (r p i : Nat) (s : Tape) := assemble (frame x (p*i)) r s

theorem header (x : Row) (r p i : Nat) (s : Tape) :
    Through (install x r p i s) (frame x (p*i)) r := fun _ l => if_pos l

theorem suffix (x : Row) (r p i : Nat) (s : Tape) :
    tail (install x r p i s) r=s := by
  funext j
  rw [tail,install,assemble,if_neg (by omega)]
  congr 1
  omega

theorem determine (h : Through x y r) (e : tail x r=s) : x=assemble y r s := by
  funext z
  rw [assemble]
  split
  next l => exact h z l
  next l =>
    rw [←e,tail]
    congr 1
    omega

theorem original (x : Row) (r p : Nat) : install x r p 0 (tail x r)=x := by
  rw [install,Nat.mul_zero,Ruler.origin]
  exact (determine (x:=x) (y:=x) (r:=r) (fun _ _ => rfl) rfl).symm

theorem Drive.loop (h : Drive x r p k) (i : Nat) (s : Tape) :
    install x r p (i+2^(k+1)) s=install x r p i s := by
  apply determine _ (suffix _ _ _ _ _)
  intro z l
  rw [header _ _ _ _ _ z l,Nat.mul_add]
  exact (h.period _ z l).symm

theorem Drive.call (h : Drive x r p k) (i : Nat) (s : Tape) :
    frame (install x r p i s) (duration p k) = install x r p (i+1) (action x r p k i s) := by
  apply determine
  · intro z l
    rw [(header x r p i s).time _ z l,←Ruler.add]
    exact (h.rotate i z l).symm
  have u := receive (install x r p i s) r 0 (duration p k)
  rw [Nat.zero_add,Ruler.origin,suffix,(header _ _ _ _ _).equal,←offset] at u
  exact u

def runData (x : Row) (r p k i : Nat) (s : Tape) : Nat → Tape
  | 0 => s
  | j+1 => action x r p k (i+j) (runData x r p k i s j)

theorem Drive.visits (h : Drive x r p k) (i : Nat) (s : Tape) (j : Nat) :
    frame (install x r p i s) (duration p k*j) =
      install x r p (i+j) (runData x r p k i s j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Ruler.origin];rfl
  | succ j ih => rw [Nat.mul_succ,Ruler.add,ih,h.call,runData,Nat.add_assoc]

theorem Drive.execute (h : Drive x r p k) (i : Nat) (s : Tape) (j : Nat) :
    let data := fun t => tail (frame (install x r p i s) (duration p k*t)) r
    data (j+1)=action x r p k (i+j) (data j) := by
  dsimp only
  rw [h.visits,h.visits,suffix,suffix,runData]

/-- One and the same original row, without inserting a fresh suffix. -/
theorem Drive.autonomous (h : Drive x r p k) (j : Nat) :
    tail (frame x (duration p k*(j+1))) r =
      action x r p k j (tail (frame x (duration p k*j)) r) := by
  have u := h.execute 0 (tail x r) j
  dsimp only at u
  rwa [original,Nat.zero_add] at u

theorem Drive.switch (h : Drive x r p k) (i : Nat) (s : Tape) :
    let a := install x r p i s
    let b := install x r p (i+2^k) s
    a (-↑r)≠b (-↑r) ∧ ∀z, z≠ -↑r → a z=b z := by
  dsimp only
  have t := h.half (p*i)
  constructor
  · rw [header _ _ _ _ s _ (by omega),header _ _ _ _ s _ (by omega),Nat.mul_add]
    exact t.1
  intro z l
  rw [install,install,assemble,assemble,Nat.mul_add]
  split
  next => exact t.2 z (by omega)
  rfl

theorem Drive.write (h : Drive x r p k) (i : Nat) (e : s 0=false) :
    tail (frame (install x r p i s) 1) r 1≠
      tail (frame (install x r p (i+2^k) s) 1) r 1 := by
  rw [immediate (by rw [suffix,e]),immediate (by rw [suffix,e]),suffix,suffix]
  exact fun g => (h.switch i s).1 (Bool.xor_right_inj.mp g)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
