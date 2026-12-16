import Rule30.QueueDialDuskClock

/-! Only a bounded 34-step preparation depends on the mask. Both installations have fixed periodic tails and a finite patch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

variable (w : Word)
def offset := if mask w then 34 else 0
def extra := if mask w then 78 else 0
def origin := frame (initial w) (offset w)

theorem bias (i : Int) (h : i+68<0) : origin w i=(sky i ^^ mask w) := by
  rw [origin,offset]
  cases mask w
  · simp only [Bool.false_eq_true,if_false,Ruler.origin,Bool.xor_false,western w i (by omega),Int.sub_zero]
  rw [if_pos rfl,boundary _ _ (western w) _ _ (by omega),Int.sub_zero,invert,Bool.xor_true]

theorem westernPhase (i : Int) (l : i< -↑(extra w)) : origin w i=sky (i+↑(extra w)) := by
  unfold extra at *
  rw [origin,offset]
  cases e : mask w <;> rw [e] at l
  · simp only [Bool.false_eq_true,if_false,Int.natCast_zero] at *
    rw [Ruler.origin,western w i (by omega),Int.sub_zero];simp
  simp only [if_true] at *
  rw [boundary _ _ (western w) _ _ (by omega),Int.sub_zero,invert,show (↑(78:Nat):Int)=78 from rfl,flipped]

theorem eastern : ∀i>cap w,origin w i=false := (Pulse.dark (blank w) (offset w)).2

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 12 => sky (-1-↑i.val),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start v := -↑(extra v)
  data v := List.ofFn fun i : Fin (extra v+v.length+2) => origin v (↑i.val-↑(extra v))

theorem produced : code.row w=origin w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i g
    rw [westernPhase w i g]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    unfold sky
    congr 1;apply Fin.ext;simp only [phase];omega
  rename_i g
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rename_i f
  rw [List.length_ofFn] at f
  rw [eastern w i (by unfold cap;omega)]
  simp [Watched.code,Period.read]

theorem unit (t : Nat) : (clock w).row (offset w+t)=frame (origin w) t := by
  rw [Clock.row,show (clock w).P=1 from rfl,Nat.one_mul,Ruler.add];rfl

theorem root : (clock w).row (offset w)=origin w := by
  rw [Clock.row,show (clock w).P=1 from rfl,Nat.one_mul];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
