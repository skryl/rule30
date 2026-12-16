import Rule30.CopperGuardBatchContact

/-!
A fixed pair of periodic exteriors and shared patch geometry.
The loader encodes the input by the ordinary Siren compiler.
There is no case switch or readout of its later evolution.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower wall wall_read)

def startRow (s n : Nat) (w : Word) := Copper.place (seed s n w) (socket s n).station
def encoding (s n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := (socket s n).floor+1
  data v := List.ofFn fun i : Fin (socket s n).cells =>
    startRow s n (Siren.encode v) ((socket s n).floor+1+↑i.val)

def initialRow (s n j : Nat) (b : Bool) := (encoding s n).row (source s n j b)

variable (s n : Nat) (v : Word)

theorem links : (socket s n).links=(socket s n).tick+1 := by
  rw [Socket.links,show (socket s n).allowance=0 from Nat.mul_zero _]
  omega

theorem geometry :
    (encoding s n).start v= -327 ∧ ((encoding s n).data v).length=(socket s n).cells := by
  refine ⟨?_,List.length_ofFn⟩
  change (socket s n).floor+1= -327
  rw [Socket.floor,Socket.spare,links]
  omega

theorem left : Lower (startRow s n v) (socket s n).floor 0 := by
  have g := (Coupler.downstream (below s n v)
    ((socket s n).links-(socket s n).tick+(socket s n).spare)).phase
    (u:=0) (by unfold Socket.spare;omega)
  have := (socket s n).reserved
  intro i
  rw [startRow,Copper.place,show (socket s n).station+((socket s n).floor-↑i)=
    (socket s n).west-41*↑((socket s n).links-(socket s n).tick+(socket s n).spare:Nat)-↑i
    by unfold Socket.floor Socket.west Socket.station;omega,g]

theorem right (i : Int) (h : ↑(socket s n).width-(socket s n).station≤i) :
    startRow s n v i=false := by
  rw [startRow,Copper.place,header _ _ _ _ (by omega),(socket s n).north _ (by omega)]

theorem assembled : (encoding s n).row v=startRow s n (Siren.encode v) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤(socket s n).floor
  · rw [if_pos (by omega),wall_read]
    have z := left s n (Siren.encode v) ((socket s n).floor+1-i-1).toNat
    rw [show (socket s n).floor-↑((socket s n).floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show (socket s n).floor+1+↑(i-((socket s n).floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,Socket.cells] at a
  rw [right _ _ _ _ (by omega)]
  simp [Period.read]

variable (j : Nat) (b : Bool)
theorem installed : initialRow s n j b=startRow s n (input s n j b) := assembled s n (source s n j b)

theorem physical (t : Nat) (i : Int) :
    Ruler.frame (initialRow s n j b) t (i-(socket s n).station)=
      Ruler.frame (seed s n (input s n j b)) t i := by
  rw [installed,Ruler.frame,Ruler.frame,startRow,Copper.translate]
  congr 1;omega

theorem moved (k : Nat) (i : Int) :
    (board s n j b).row (stamp s n j b k) i=
      run (initialRow s n j b) (tick s n j b k) (i-(socket s n).station+↑(tick s n j b k)) :=
  (physical s n j b (tick s n j b k) i).symm

theorem capture (h : j≤s) : run (initialRow s n j b) (socket s n).tick (socket s n).origin=b := by
  rw [installed,startRow,Copper.translate,(socket s n).place,latch _ _ _ h]

end Rule30.Copper.GuardBatch
