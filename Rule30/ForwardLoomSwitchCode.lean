import Rule30.ForwardLoomSwitchAlarm

/-! A fixed pair of periodic backgrounds. The lower controller has
no state argument. Only the ten-cell launch profile uses the state. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Center.Reverse (word short)

def symbol : State → Nat
  | .first => 49
  | .second => 609
  | .third => 429

def seed (n : Nat) (b : State) : Row := fun i =>
  if i<atSite n then plate (atSite n) 0 i else (symbol b).testBit (i-atSite n).toNat

theorem packet (n : Nat) (b : State) : Packet (seed n b) n b := by
  constructor
  · intro i hi
    rw [seed,if_pos hi];rfl
  have a : word (seed n b) (atSite n) 10=symbol b := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i<10
    · rw [Center.word_bit _ _ e,seed,if_neg (by omega),
        show (atSite n+↑i-atSite n).toNat=i by omega]
    have v := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 10≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) v),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases b <;> decide : symbol b<2^10) v)]
  rw [a]
  cases b <;> decide +kernel

def row (w : Tape) (b : State) := planted w (seed (base w) b)
def pad (l : Nat) := 143*(duration l/4+1)
def origin (l : Nat) : Int := 8-↑(pad l)
def width (w : Tape) := pad w.length+13*base w+10

def code (ops : List Bool → Tape) (init : List Bool → State) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (123-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start a := origin (ops a).length
  data a := List.ofFn fun i : Fin (width (ops a)) =>
    row (ops a) (init a) (origin (ops a).length+↑i.val)

theorem lower (w : Tape) (b : State) (i : Int) (e : i<atSite (base w)) :
    row w b i=if i≤Toggle.ray (duration w.length) then Toggle.west (duration w.length) i
      else controller (coast w.length) w i := by
  rw [row,planted,Toggle.join,load,fuse,if_pos (show i<atSite (front (coast w.length) w) from e)]

theorem higher (w : Tape) (b : State) (i : Int) (e : atSite (base w)≤i) :
    row w b i=(symbol b).testBit (i-atSite (base w)).toNat := by
  rw [row,planted,Toggle.join,if_neg (by dsimp [Toggle.ray];dsimp [atSite,site] at e;omega),
    load,fuse,if_neg (show ¬i<atSite (front (coast w.length) w) from by dsimp [base] at e;omega),
    seed,if_neg (by omega)]

theorem encoded (ops : List Bool → Tape) (init : List Bool → State) (a : List Bool) :
    (code ops init).row a=row (ops a) (init a) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.get_eq_getElem,List.length_ofFn]
  by_cases e : i<origin (ops a).length
  · rw [if_pos e,lower _ _ _ (by dsimp [origin] at e;dsimp [atSite,site];omega),
      if_pos (by dsimp [Toggle.ray];dsimp [origin,pad] at e;omega),
      Toggle.below _ _ (by dsimp [origin,pad] at e;omega),Toggle.plain]
    simp only [Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    apply same
    dsimp [origin,pad,duration,coast] at *
    omega
  rw [if_neg e]
  split
  · rw [List.getElem_ofFn,show origin (ops a).length+↑(i-origin (ops a).length).toNat=i by omega]
  rename_i g
  have h : atSite (base (ops a))+10≤i := by
    dsimp [origin,width] at *
    dsimp [atSite,site]
    omega
  rw [higher _ _ _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by cases init a <;> decide : symbol (init a)<2^10)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [Watched.code,Period.read]

theorem exact (ops : List Bool → Tape) (init : List Bool → State) (a : List Bool) :
    Prefix.alarm.eventually ((code ops init).row a) ↔ (ops a).foldl act (init a)=.first := by
  rw [encoded]
  exact detector (packet _ _)

theorem time (w : Tape) (b : State) :
    (w.foldl act b=.first → first (row w b) (5434*w.length+16)) ∧
    (w.foldl act b≠.first → ¬rings (row w b)) := by
  rw [show 5434*w.length+16=duration w.length+16 by dsimp [duration,coast];omega]
  exact result (packet _ _)

end Rule30.ForwardLoom.Switch
