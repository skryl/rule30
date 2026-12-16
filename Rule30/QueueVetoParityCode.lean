import Rule30.QueueVetoParityControl

/-! A finite patch between two fixed backgrounds. An empty
label is represented like a single zero. The clock and patch
may depend on the input. Only the reservation age, contact
site and phase calibration are shared across each width. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def spare (w : Word) (b : Bool) := 13-(4+entry w b)%13
def floor (w : Word) (b : Bool) : Int := -41*↑(spare w b)
def roof (w : Word) (b : Bool) := -site w b
def width (w : Word) (b : Bool) := (roof w b-floor w b).toNat
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start u := floor u.tail (u.headD false)+1
  data u := List.ofFn fun i : Fin (width u.tail (u.headD false)) =>
    start u.tail (u.headD false) (floor u.tail (u.headD false)+1+↑i.val)

variable (w : Word) (b : Bool)

theorem left : Lower (start w b) (floor w b) 0 := by
  have q := Copper.rewound (signal w b).1.1
  have h := (Coupler.downstream q (entry w b+spare w b)).phase (u:=0) (by unfold spare;omega)
  have := appointment w b
  intro i
  rw [start,Copper.place,show site w b+(floor w b-↑i)=
    station w b-41*↑(date w b)-41*↑(entry w b+spare w b:Nat)-↑i by unfold floor site;omega,h]

theorem right (i : Int) (l : roof w b<i) : start w b i=false := by
  unfold roof at l
  rw [start,Copper.place,header _ _ _ (by omega)]
  have u : 1≤(site w b+i).toNat := by omega
  have z := top (site w b+i).toNat
  rw [Int.zero_add,Int.toNat_of_nonneg (by omega)] at z
  rw [z]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) u))

theorem installed (u : Word) : encoding.row u=start u.tail (u.headD false) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  generalize u.tail=v
  generalize u.headD false=a
  by_cases h : i≤floor v a
  · rw [if_pos (by omega),wall_read]
    have z := left v a (floor v a+1-i-1).toNat
    rw [show floor v a-↑(floor v a+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor v a+1+↑(i-(floor v a+1)).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,width] at g
  rw [right _ _ i (by omega)]
  simp [Period.read]

end Rule30.QueueVeto.Parity
