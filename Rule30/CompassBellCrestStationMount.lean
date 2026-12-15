import Rule30.CompassBellCrestStationClock
import Rule30.WatchHeadPilotEncode
import Rule30.WatchEncoding

/-!
One 58-bit patch between the same two exteriors. Bit 47 of the patch
is the only difference between the initial tapes 1 and 10. On the
right, every cell from site 48 onwards is exactly an earlier or later
snapshot of the same pilot. The left boundary can therefore carry a
receiver without disturbing the moving observations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Ruler (frame)
open Watched.Control (wall wall_read)
open Example (input)

def payload (b : Bool) : Nat := if b then 0x15689da6abf1de4 else 0x15609da6abf1de4

def stripe : Nat := 0x54cf259fb5dc7f382511a0731f6eac276848

def right : Period :=
  ⟨List.ofFn fun i : Fin 143 => stripe.testBit i.val,by rw [List.length_ofFn];decide⟩

def install : Encoding where
  left := wall
  right := right
  start := fun _ => 1
  data := fun w => List.ofFn fun i : Fin 58 => (payload (decide (w.length=1))).testBit i.val

def line (b : Bool) : Row := fun i =>
  if i≤0 then Watched.Control.ground 0 (-i).toNat else
  if i≤58 then (payload b).testBit (i-1).toNat else stripe.testBit ((i-59).toNat%143)

theorem installed (b : Bool) : install.row (input b)=line b := by
  have q : decide ((input b).length=1)=b := by cases b <;> rfl
  funext i
  rw [Encoding.row,line]
  dsimp only [install]
  split
  · rw [wall_read,if_pos (by omega),show 1-i-1= -i by omega]
  rw [if_neg (by omega)]
  split
  · rename_i h
    simp only [List.length_ofFn] at h
    simp only [List.get_eq_getElem,List.getElem_ofFn,q]
    rw [if_pos (by omega)]
  rename_i h
  simp only [List.length_ofFn] at h
  rw [if_neg (by omega)]
  simp only [right,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,
    show (i-1).toNat-58=(i-59).toNat by omega]

theorem oneBit (i : Int) : line true i=line false i ↔ i≠48 := by
  unfold line
  split;· simp;omega
  split
  · rw [show payload true=payload false ^^^ 2^47 by decide,
      Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=48
    · subst i;decide
    rw [decide_eq_false (by omega),Bool.xor_false]
    simp [e]
  simp;omega

def start (b : Bool) : Nat := if b then 21 else 281

private def packed : Nat :=
  0x7ed771fce0944681cc7dbab09da122a6792cfdaee3f9c1288d0398fb75613b42454cf259fb5dc7f382511a0731f6eac276848a99e4b3f6bb8fe704a2340e63edd584ed091533c9050

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem block : Packet.Has HeadPilot.seed (-4) 580 packed := by
  have e : ∀ i : Fin 580, packed.testBit i.val=HeadPilot.seed (-4+↑i.val) := by
    decide +kernel
  exact fun i h => e ⟨i,h⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem short (b : Bool) (i : Fin 11) :
    (Packet.evolve packed (start b)).testBit i.val=(payload b).testBit (47+i.val) := by
  decide +revert +kernel

private theorem long (i : Fin 143) :
    stripe.testBit i.val=HeadPilot.tail (7+110*21+↑i.val) := by
  decide +revert +kernel

theorem mount (b : Bool) (i : Int) (h : -4≤i) :
    line b (52+i)=frame HeadPilot.seed (start b) i := by
  rw [line,if_neg (by omega)]
  split
  · have g := Quad.Glider.after (m:=11) block (start b) (by cases b <;> decide)
    let j := (i+4).toNat
    have z : j<11 := by unfold j;omega
    have u := (short b ⟨j,z⟩).symm.trans (g j z)
    change (payload b).testBit (47+j)=frame _ _ (-4+↑j) at u
    rw [show -4+(j:Int)=i by unfold j;omega,
        show 47+j=(52+i-1).toNat by unfold j;omega] at u
    exact u
  rw [HeadPilot.rotate _ _ (by omega),long ⟨(52+i-59).toNat%143,by omega⟩,
    HeadPilot.tail,HeadPilot.tail]
  congr 2
  cases b <;> simp only [start,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem during (b : Bool) (t : Nat) (i : Int) (h : -4≤i) :
    run (line b) t (52+i+↑t)=frame HeadPilot.seed (start b+t) i := by
  induction t generalizing i with
  | zero => simpa [run] using mount b i h
  | succ t ih =>
    rw [Nat.add_succ (start b) t,HeadPilot.tick,run,step,
      show 52+i+↑(t+1:Nat)-1=52+i+↑t by omega,
      show 52+i+↑(t+1:Nat)+1=52+(i+2)+↑t by omega,
      show 52+i+↑(t+1:Nat)=52+(i+1)+↑t by omega,
      ih i h,ih (i+1) (by omega),ih (i+2) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
