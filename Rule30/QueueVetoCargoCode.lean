import Rule30.QueueVetoCargoAlarm

/-! Fixed periodic exteriors. The patch starts at the same
site for every input. Its length depends only on data length. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

def floor : Int := -328
def roof (n : Nat) : Int := 5-site n
def width (n : Nat) := (roof n-floor).toNat

def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start _ := floor+1
  data v := List.ofFn fun i : Fin (width v.tail.length) =>
    start v.tail (v.headD false) (floor+1+↑i.val)

variable (w : Word) (b : Bool)

theorem left : Lower (start w b) floor 0 := by
  have h : Lower (start w b) 0 5 := by
    have q := (Copper.rewound (signal w b).1.1).west
    rw [show station w.length-41*↑(date w.length)-41=site w.length by unfold site;omega] at q
    intro i
    rw [start,Copper.place,show site w.length+(0-↑i)=site w.length-↑i by omega]
    exact q i
  exact (Coupler.downstream h 8).phase (by decide)

theorem right (i : Int) (l : roof w.length<i) : start w b i=false := by
  unfold roof at l
  rw [start,Copper.place,header _ _ _ (by omega)]
  have u : 6≤(site w.length+i).toNat := by omega
  have z := top (site w.length+i).toNat
  rw [Int.zero_add,Int.toNat_of_nonneg (by omega)] at z
  rw [z]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 34<2^6) (Nat.pow_le_pow_right (by decide) u))

theorem installed : encoding.row (b::w)=start w b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,List.tail_cons,List.headD_cons]
  by_cases h : i≤floor
  · rw [if_pos (by omega),wall_read]
    have z := left w b (floor+1-i-1).toNat
    rw [show floor-↑(floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor+1+↑(i-(floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [right w b i (by omega)]
  simp [Period.read]

end Rule30.QueueVeto.Cargo
