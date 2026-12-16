import Rule30.QueueVetoConvoyCommand

/-! The same patch interval and fixed exteriors for the two
equal-length inputs. The source bit at position five is read
in the encoder to recover the branch of the prelude. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CopperGuard.Two (hitAt)

def links (b : Bool) (n : Nat) := (last b n).atWire+1
def shift (b : Bool) (n : Nat) := (last b n).station-41*↑(links b n)
def mount (b : Bool) (n : Nat) := Copper.place (last b n).seed (shift b n)
def reach (b : Bool) (n : Nat) := (↑socket.width-shift b n+327).toNat
def cells (n : Nat) := max (reach false n) (reach true n)
def label (v : Word) := (v[5]?).getD false
def encode (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data v := List.ofFn fun i : Fin (cells n) => mount (label v) n (-327+↑i.val)

def row (b : Bool) (n : Nat) := (encode n).row (source b n)

variable (b : Bool) (n : Nat)

theorem left : Lower (mount b n) (-328) 0 := by
  have g := (Coupler.downstream (Copper.rewound (last b n).panel.1) 9).phase
    (u:=0) (by decide)
  intro i
  rw [mount,Copper.place,show shift b n+(-328-↑i)=
    (last b n).station-41*↑((last b n).atWire)-41*↑(9:Nat)-↑i by unfold shift links;omega,g]

theorem right (i : Int) (l : -327+↑(cells n)≤i) : mount b n i=false := by
  have u : reach b n≤cells n := by cases b <;> unfold cells <;> omega
  unfold reach at u
  change (ready b n).c.x (shift b n+i)=_
  rw [(ready b n).header _ (by omega),socket.north _ (by omega)]

theorem installed : row b n=mount b n := by
  funext i
  rw [row,Encoding.row]
  have z : label (source b n)=b := by cases b <;> rfl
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
  rw [installed,mount,Copper.translate,point,show shift b n+(i+↑t-shift b n)=i+↑t by omega]
  rfl

theorem moving (k : Nat) (i : Int) :
    run (row b n) (tick b n k) (point b n (tick b n k) i)=
      (clock b n).row (stamp b n k) i := physical b n _ i

theorem localRun (w : Slot) (t : Nat) (i : Int) :
    run (row b n) (w.atWire+t) (point b n w.atWire i)=
      run (result (ready b n).c w) t i := by
  have z : result (ready b n).c w=frame (ready b n).c.x w.atWire := by
    rw [result,meeting,←Ruler.add,←Ruler.add]
    rfl
  rw [z,Copper.Fuse.shifted,frame,installed,mount,Copper.translate,←run_add,
    Nat.add_comm t,point]
  rw [show shift b n+(i+↑w.atWire-shift b n)=i+↑w.atWire by omega]
  rfl


end Rule30.QueueVeto.Convoy
