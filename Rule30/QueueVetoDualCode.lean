import Rule30.QueueVetoDualReject

/-! Fixed exteriors and a width-only clock. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

def extra (n : Nat) := 13-(4+(links n-date n))%13
def floor (n : Nat) : Int := -41*↑(extra n)
def roof (n : Nat) := crown n-shift n
def width (n : Nat) := (roof n-floor n).toNat

def encode : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start u := floor u.tail.length+1
  data u := List.ofFn fun i : Fin (width u.tail.length) =>
    boot u.tail (u.headD false) (floor u.tail.length+1+↑i.val)

variable (w : Word) (b : Bool)

theorem left : Lower (boot w b) (floor w.length) 0 := by
  have q := Copper.rewound (rawPanel w b).1
  have h := (Coupler.downstream q (links w.length-date w.length+extra w.length)).phase
    (u:=0) (by unfold extra;omega)
  have := enough w.length
  intro i
  rw [boot,Copper.place,show shift w.length+(floor w.length-↑i)=
    base w.length-41*↑(date w.length)-41*↑(links w.length-date w.length+
      extra w.length:Nat)-↑i by unfold floor base hub;omega,h]

theorem right (i : Int) (l : roof w.length<i) : boot w b i=false := by
  unfold roof at l
  rw [boot,Copper.place,upper _ _ _ (by omega),train,
    if_neg (by unfold crown at l;omega),if_neg (by unfold crown at l;omega),
    decide_eq_false (by omega)]

theorem installed (u : Word) : encode.row u=boot u.tail (u.headD false) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  generalize u.tail=v
  generalize u.headD false=a
  by_cases h : i≤floor v.length
  · rw [if_pos (by omega),wall_read]
    have z := left v a (floor v.length+1-i-1).toNat
    rw [show floor v.length-↑(floor v.length+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor v.length+1+↑(i-(floor v.length+1)).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,width] at g
  rw [right _ _ i (by omega)]
  simp [Period.read]

end Rule30.QueueVeto.Frontier.Dual
