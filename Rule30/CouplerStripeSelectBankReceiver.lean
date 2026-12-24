import Rule30.CouplerStripeSelectBankChannel

/-! The finite gate chain writes its output to a chosen
physical register. Its lower registers are supplied independently.
Changing the initial command changes one site only. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right Shared)
open Gate (Op)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (row installed load lower tap west eastBlank copy independent displacement)

def seed (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :=
  row (channel xs n) (source xs n b) n w

def adjust (xs : List Op) (n : Nat) := displacement (date xs n) n

def pin (xs : List Op) (n : Nat) := origin xs n-adjust xs n

theorem loaded (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    installed (seed xs n w b) (date xs n) n w (Gate.follow xs b) :=
  load (arrives xs n b) n w

theorem inputs (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    let y := ray (seed xs n w b) (date xs n)
    (∀i,i<n → y (tap i)=w i) ∧ Command y (tap n) (Gate.follow xs b) :=
  ⟨lower (loaded _ _ _ _),(loaded _ _ _ _).2⟩

theorem positive (xs : List Op) (n : Nat) : 1≤origin xs n := by
  have e := Gate.positive (program xs)
  unfold origin start
  omega

theorem blankRight (xs : List Op) (n : Nat) (b : Bool) (j : Int)
    (l : origin xs n+1<j) : source xs n b j=false := by
  unfold origin at l
  rw [source,raw,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem finite (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (i : Int) :
    (i≤ -28*↑(date xs n) → seed xs n w b i=Carrier.background i) ∧
    (pin xs n+1<i → seed xs n w b i=false) := by
  refine ⟨west (loaded _ _ _ _) i,?_⟩
  intro h
  apply eastBlank (b:=origin xs n+1)
    (blankRight xs n b)
  have e := positive xs n
  unfold pin adjust at h
  change max 0 (0+(origin xs n+1))-displacement (date xs n) n<i
  omega

theorem same (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (j : Int)
    (l : 1≤j) : seed xs n w b (j-adjust xs n)=source xs n b j := by
  rw [seed,copy _ _ _ _ _ (by change 0<adjust xs n+(j-adjust xs n);omega)]
  rw [show displacement (channel xs n).time n+(j-adjust xs n)-(channel xs n).distance=j by
    change adjust xs n+(j-adjust xs n)-0=j
    omega]

theorem initial (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    Command (seed xs n w b) (pin xs n) b := by
  have l := positive xs n
  have e := rawCommand (program xs) (lag n) b
  rw [Command,pin,same _ _ _ _ _ l,
    show origin xs n-adjust xs n+1=origin xs n+1-adjust xs n by omega,
    same _ _ _ _ _ (by omega)]
  exact e

theorem fixed (xs : List Op) (n : Nat) (w : Nat → Bool) (i : Int)
    (h : i≠pin xs n) : seed xs n w false i=seed xs n w true i := by
  by_cases u : i≤ -adjust xs n
  · exact independent _ _ _ _ _ i u
  have e (b : Bool) : seed xs n w b i=source xs n b (i+adjust xs n) := by
    simpa using same xs n w b (i+adjust xs n) (by omega)
  have l : i+adjust xs n≠origin xs n := by unfold pin at h;omega
  rw [e,e,source,raw,raw]
  unfold origin at l
  rw [if_neg l,if_neg l]

theorem through (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool)
    (t : Nat) (j : Int) (l : 1≤j) :
    right (seed xs n w b) t (j-adjust xs n)=right (source xs n b) t j := by
  induction t generalizing j with
  | zero => rw [Switch.Register.start,Switch.Register.start];exact same _ _ _ _ _ l
  | succ t ih =>
    rw [Switch.Register.advance,Switch.Register.advance,
      show j-adjust xs n+1=j+1-adjust xs n by omega,
      show j-adjust xs n+2=j+2-adjust xs n by omega,
      ih j l,ih _ (by omega),ih _ (by omega)]

theorem programAt (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool)
    (ls ys : List Op) (p : program xs=ls++ys) :
    let x := seed xs n w b
    let t := lag n+Gate.elapsed ls
    let y := fun j => right x t (j-adjust xs n)
    (∀j,1≤j → j<Gate.size ys → y j=Gate.tape ys j) ∧
      Command y (Gate.size ys) (Gate.follow ls b) := by
  have h : Gate.Has (right (source xs n b) (lag n)) (ls++ys) b := by
    rw [←p]
    exact prepared _ _ _
  have q := Gate.route ls ys b h
  have z := Gate.positive ys
  dsimp only
  constructor
  · intro j l u
    rw [through _ _ _ _ _ _ l,Switch.Register.add,q.lower _ (by omega) u]
  dsimp only [Command]
  constructor
  · rw [through _ _ _ _ _ _ z,Switch.Register.add,q.command.1]
  rw [through _ _ _ _ _ _ (by omega),Switch.Register.add,q.command.2]

theorem footer (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    Window (ray (seed xs n w b) (date xs n)) (tap n)
      (!Gate.follow xs b) (!Gate.follow xs b) := by
  have e (k : Int) (u : 0≤k) :
      ray (seed xs n w b) (date xs n) (↑(tap n)+k)=
        right (source xs n b) (date xs n) (1+k) := by
    rw [←through _ _ w _ _ _ (by omega),Switch.Register.west,adjust,displacement,
      show 1+k-(2*↑(date xs n)-(↑(tap n)-1))+2*↑(date xs n)=↑(tap n)+k by omega]
  rw [Window,e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)]
  exact (received xs n b).2

end Rule30.WriteChain.Select.Bank
