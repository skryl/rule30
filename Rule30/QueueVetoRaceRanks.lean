import Rule30.QueueVetoRaceCode

/-! Every power-of-two time produces a rightmost discrepancy.
At the left, the periodic medium changes phase in the moving frame.
At the right we have zeroes. This gives an effective address at
every rank on the installed row, with no finite depth limit. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (a b : Bool)

theorem west (t : Nat) (x : Int) (l : x+↑t<14) :
    run (row a b) t x=bit (x-12+39*↑t) := by
  induction t generalizing x with
  | zero =>
    rw [run,base _ _ x (by omega)]
    congr 1
    omega
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show x-1-12+39*↑t=x-12+39*↑t-1 by omega,
      show x+1-12+39*↑t=x-12+39*↑t+1 by omega,tick]
    congr 1
    omega

theorem different (i : Nat) :
    ∃d : Fin 8,bit (40*↑(2^i:Nat)-↑d.val)≠bit (-↑d.val) := by
  have g : 0<(2^i:Nat)%143 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega
  let k : Fin 143 := ⟨(2^i:Nat)%143,by omega⟩
  apply Classical.byContradiction
  intro f
  apply (by decide +kernel : ∀j : Fin 143,0<j.val →
    ¬∀d : Fin 8,bit (40*↑j.val-↑d.val)=bit (-↑d.val)) k g
  intro d
  rw [same (j:=40*↑(2^i:Nat)-↑d.val) (by unfold k;dsimp;omega)]
  exact Classical.byContradiction (fun h => f ⟨d,h⟩)

def changed (a b : Bool) (i j : Nat) :=
  Ruler.frame (row a b) (2^i) (38-↑j) ^^ row a b (38-↑j)
def bound (i : Nat) := 34+286*2^i
def rank (a b : Bool) (i : Nat) : Int :=
  38-↑(Odometer.first (changed a b i) (bound i))

theorem edge (i : Nat) :
    Rightmost (Ruler.frame (row a b) (2^i)) (row a b) (rank a b i) := by
  have z := Odometer.first_spec (changed a b i) (bound i)
  constructor
  · intro f
    unfold rank at f
    have h := z.2.2 (by simp [changed,f])
    have pos : 0≤(↑(2^i:Nat):Int) := Int.ofNat_nonneg _
    obtain ⟨d,v⟩ := different i
    have p := z.2.1 (26+286*2^i+d.val) (by rw [h];unfold bound;omega)
    let x : Int := 12-286*↑(2^i:Nat)-↑d.val
    have e : Ruler.frame (row a b) (2^i) x=row a b x := by
      rw [changed,show 38-↑(26+286*2^i+d.val:Nat)=x by unfold x;omega] at p
      simpa [Odometer.blank] using p
    rw [Ruler.frame,west _ _ _ _ (by unfold x;omega),base _ _ _ (by unfold x;omega),
      same (j:=40*↑(2^i:Nat)-↑d.val) (by unfold x;omega),
      same (i:=2+(x-14)) (j:=-↑d.val) (by unfold x;omega)] at e
    exact v e
  intro j l
  by_cases h : 39≤j
  · rw [blank _ _ j h]
    have t := ((start a b).higher 7)
    rw [show data a b >>> 7=0 by cases a <;> cases b <;> decide] at t
    have q := t.run (2^i) (j-39).toNat
    have g (n : Nat) : Ray.walk 0 n=0 := by
      induction n with
      | zero => rfl
      | succ _ ih => rw [Ray.walk,ih];rfl
    rw [g,show 32+↑(7:Nat)+((↑(j-39).toNat):Int)=j by omega] at q
    simpa using q
  have p := z.2.1 (38-j).toNat (by unfold rank at l;omega)
  rw [changed,show 38-((↑(38-j).toNat):Int)=j by omega] at p
  simpa [Odometer.blank] using p

theorem taps (i : Fin 4) : rank a b i.val=32+↑(offset i.val) := by
  have u : Ray.walk (data a b >>> offset i.val) (2^i.val)=(data a b >>> offset i.val) ^^^ 1 :=
    (by decide +kernel : ∀a b,∀k : Fin 4,
      Ray.walk (data a b >>> offset k.val) (2^k.val)=(data a b >>> offset k.val) ^^^ 1) a b i
  exact (edge a b _).unique (((start a b).higher _).changed u)

end Rule30.QueueVeto.Race
