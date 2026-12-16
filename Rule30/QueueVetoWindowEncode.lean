import Rule30.QueueVetoWindowTime

/-! One finite patch family, parametrized by a free alignment
offset fixed independently of the data. The exterior periods,
patch endpoints at each width and detector are common. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open Frontier (crown)

def links (n k : Nat) := trigger n k+1
def shift (n k : Nat) := station n k-41*↑(links n k)
def mount (w : Word) (k : Nat) := Copper.place (line w k) (shift w.length k)
def cells (n k : Nat) := (↑socket.width+crown n-shift n k+327).toNat

def patch (f : Word → Row) (len : Nat → Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data w := List.ofFn fun i : Fin (len w.length) => f w (-327+↑i.val)

def encode (k : Nat) := patch (fun w => mount w k) (fun n => cells n k)

def row (w : Word) (k : Nat) := (encode k).row w

variable (w : Word) (k : Nat)

theorem left : Lower (mount w k) (-328) 0 := by
  have g := (Coupler.downstream (Copper.rewound (response w k).1.1) 9).phase
    (u:=0) (by decide)
  intro i
  rw [mount,Copper.place,show shift w.length k+(-328-↑i)=
    station w.length k-41*↑(trigger w.length k)-41*↑(9:Nat)-↑i by unfold shift links;omega,g]

theorem right (i : Int) (l : -327+↑(cells w.length k)≤i) : mount w k i=false := by
  unfold cells at l
  rw [mount,Copper.place,header _ _ _ (by omega),top,socket.north _ (by omega)]

private theorem flat (f : Word → Row) (len : Nat → Nat)
    (a : Lower (f w) (-328) 0) (b : ∀i : Int,-327+↑(len w.length)≤i → f w i=false) :
    (patch f len).row w=f w := by
  funext i
  rw [Encoding.row]
  dsimp only [patch]
  by_cases h : i< -327
  · rw [if_pos h,wall_read]
    have e := a (-327-i-1).toNat
    rw [show -328-↑(-327-i-1).toNat=i by omega] at e
    exact e.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show -327+↑(i- -327).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn] at g
  rw [b i (by omega)]
  simp [Period.read]

theorem encoded : row w k=mount w k :=
  flat w (fun v => mount v k) (fun n => cells n k) (left w k) (right w k)

def point (t : Nat) (i : Int) := i+↑t-shift w.length k

theorem physical (t : Nat) (i : Int) :
    run (row w k) t (point w k t i)=frame (line w k) t i := by
  rw [encoded,mount,Copper.translate,point,show shift w.length k+
    (i+↑t-shift w.length k)=i+↑t by omega]
  rfl

theorem moving (j : Nat) (i : Int) :
    run (row w k) (commandAt w j) (point w k (commandAt w j) i)=
      (clock w k).row (stamp w j) i := by rw [physical,projection]

end Rule30.QueueVeto.Window
