import Rule30.QueueVetoDeliveryContact

/-! Center the fixed detector on sites zero and one. Both inputs
share a common 533-cell western exterior, a blank eastern exterior,
and the same allocated patch interval for each number of tests. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag source)
open CopperGuard.Two (hitAt)

def links (b : Bool) (n : Nat) := (last b n).atWire+1
def shift (b : Bool) (n : Nat) := (last b n).station-41*↑(links b n)
def start (b : Bool) (n : Nat) := Copper.place (last b n).seed (shift b n)
def reach (b : Bool) (n : Nat) := (↑socket.width-shift b n+327).toNat
def cells (n : Nat) := max (reach false n) (reach true n)
def label (v : Word) := decide (v.length=4)
def encode (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data v := List.ofFn fun i : Fin (cells n) => start (label v) n (-327+↑i.val)

def row (b : Bool) (n : Nat) := (encode n).row (source b)

variable (b : Bool) (n : Nat)

theorem left : Lower (start b n) (-328) 0 := by
  have g := (Coupler.downstream (Copper.rewound (last b n).panel.1) 9).phase
    (u:=0) (by decide)
  intro i
  rw [start,Copper.place,show shift b n+(-328-↑i)=
    (last b n).station-41*↑((last b n).atWire)-41*↑(9:Nat)-↑i by unfold shift links;omega,g]

theorem right (i : Int) (l : -327+↑(cells n)≤i) : start b n i=false := by
  have u : reach b n≤cells n := by cases b <;> unfold cells <;> omega
  unfold reach at u
  change (ready b n).c.x (shift b n+i)=_
  rw [(ready b n).header _ (by omega),socket.north _ (by omega)]

theorem installed : row b n=start b n := by
  funext i
  rw [row,Encoding.row]
  have z : label (source b)=b := by cases b <;> rfl
  dsimp only [encode]
  rw [z]
  by_cases h : i< -327
  · rw [if_pos h,wall_read]
    have e := left b n (-327-i-1).toNat
    rw [show -328-↑(-327-i-1).toNat=i by omega] at e
    exact e.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show -327+↑(i- -327).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn] at a
  rw [right b n i (by omega)]
  simp [Period.read]

def point (t : Nat) (i : Int) := i+↑t-shift b n

theorem physical (t : Nat) (i : Int) :
    run (row b n) t (point b n t i)=frame (ready b n).c.x t i := by
  rw [installed,start,Copper.translate,point,show shift b n+(i+↑t-shift b n)=i+↑t by omega]
  rfl

theorem moving (k : Nat) (i : Int) :
    run (row b n) (tick b k) (point b n (tick b k) i)=
      (clock b n).row (stamp b k) i := physical b n _ i

theorem localRun (w : Job) (t : Nat) (i : Int) :
    run (row b n) (w.atWire+t) (point b n w.atWire i)=
      run (result (ready b n).c w) t i := by
  have z : result (ready b n).c w=frame (ready b n).c.x w.atWire := by
    rw [result,meeting,←Ruler.add,←Ruler.add]
    rfl
  rw [z,Copper.Fuse.shifted,frame,installed,start,Copper.translate,←run_add,
    Nat.add_comm t,point]
  rw [show shift b n+(i+↑w.atWire-shift b n)=i+↑w.atWire by omega]
  rfl

end Rule30.QueueVeto.Delivery
