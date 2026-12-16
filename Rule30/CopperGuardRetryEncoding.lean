import Rule30.CopperGuardRetryContact

/-!
A fixed pair of periodic exteriors and shared patch geometry.
The loader encodes the input by the ordinary Siren compiler.
There is no case switch or readout of its later evolution.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower wall wall_read)

def startRow (n : Nat) (w : Word) := Copper.place (seed n w) (socket n).station
def encoding (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := (socket n).floor+1
  data v := List.ofFn fun i : Fin (socket n).cells =>
    startRow n (Siren.encode v) ((socket n).floor+1+↑i.val)

def initialRow (n : Nat) (b : Bool) := (encoding n).row (source b)

variable (n : Nat) (v : Word)

theorem links : (socket n).links=(socket n).tick+1 := by
  rw [Socket.links,show (socket n).allowance=0 from Nat.mul_zero _]
  omega

theorem geometry :
    (encoding n).start v= -327 ∧ ((encoding n).data v).length=(socket n).cells := by
  refine ⟨?_,List.length_ofFn⟩
  change (socket n).floor+1= -327
  rw [Socket.floor,Socket.spare,links]
  omega

theorem left : Lower (startRow n v) (socket n).floor 0 := by
  have g := (Coupler.downstream (below n v)
    ((socket n).links-(socket n).tick+(socket n).spare)).phase
    (u:=0) (by unfold Socket.spare;omega)
  have := (socket n).reserved
  intro i
  rw [startRow,Copper.place,show (socket n).station+((socket n).floor-↑i)=
    (socket n).west-41*↑((socket n).links-(socket n).tick+(socket n).spare:Nat)-↑i
    by unfold Socket.floor Socket.west Socket.station;omega,g]

theorem right (i : Int) (h : ↑(socket n).width-(socket n).station≤i) :
    startRow n v i=false := by
  rw [startRow,Copper.place,header _ _ _ (by omega),(socket n).north _ (by omega)]

theorem assembled : (encoding n).row v=startRow n (Siren.encode v) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤(socket n).floor
  · rw [if_pos (by omega),wall_read]
    have z := left n (Siren.encode v) ((socket n).floor+1-i-1).toNat
    rw [show (socket n).floor-↑((socket n).floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show (socket n).floor+1+↑(i-((socket n).floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,Socket.cells] at a
  rw [right _ _ _ (by omega)]
  simp [Period.read]

variable (b : Bool)
theorem installed : initialRow n b=startRow n (input b) := assembled n (source b)

theorem physical (t : Nat) (i : Int) :
    Ruler.frame (initialRow n b) t (i-(socket n).station)=
      Ruler.frame (seed n (input b)) t i := by
  rw [installed,Ruler.frame,Ruler.frame,startRow,Copper.translate]
  congr 1;omega

theorem moved (j : Nat) (i : Int) :
    (board n b).row (stamp b j) i=
      run (initialRow n b) (tick n b j) (i-(socket n).station+↑(tick n b j)) :=
  (physical n b (tick n b j) i).symm

theorem capture : run (initialRow n b) (socket n).tick (socket n).origin=b := by
  rw [installed,startRow,Copper.translate,(socket n).place,latch]

end Rule30.Copper.GuardRetry
