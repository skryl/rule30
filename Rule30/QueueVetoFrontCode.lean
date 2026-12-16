import Rule30.QueueVetoFrontAlarm

/-! Period 533 to the west and a blank east on every label
in both placements. -/
namespace Rule30.QueueVeto.Frontier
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

variable (p : Route)

def extra (w : Word) (b : Bool) := 13-(4+(links w.length-(p w b).tick))%13
def floor (w : Word) (b : Bool) : Int := -41*↑(extra p w b)
def roof (w : Word) (b : Bool) := crown w.length-site p w b
def width (w : Word) (b : Bool) := (roof p w b-floor p w b).toNat
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start u := floor p u.tail (u.headD false)+1
  data u := List.ofFn fun i : Fin (width p u.tail (u.headD false)) =>
    start p u.tail (u.headD false) (floor p u.tail (u.headD false)+1+↑i.val)

variable (w : Word) (b : Bool)

theorem left : Lower (start p w b) (floor p w b) 0 := by
  have q := Copper.rewound (signal p w b).1.1
  have h := (Coupler.downstream q (links w.length-(p w b).tick+extra p w b)).phase
    (u:=0) (by unfold extra;omega)
  have := (p w b).limited
  intro i
  rw [start,Copper.place,show site p w b+(floor p w b-↑i)=
    station p w b-41*↑(p w b).tick-41*↑(links w.length-(p w b).tick+extra p w b:Nat)-↑i
      by unfold floor site;omega,h]

theorem right (i : Int) (l : roof p w b<i) : start p w b i=false := by
  unfold roof at l
  rw [start,Copper.place,rail _ _ (kept p w b) _ (by omega),train,
    if_neg (by unfold crown at l;omega),if_neg (by unfold crown at l;omega),
    decide_eq_false (by omega)]

theorem encoded (u : Word) : (encoding p).row u=start p u.tail (u.headD false) := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  generalize u.tail=v
  generalize u.headD false=a
  by_cases h : i≤floor p v a
  · rw [if_pos (by omega),wall_read]
    have z := left p v a (floor p v a+1-i-1).toNat
    rw [show floor p v a-↑(floor p v a+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor p v a+1+↑(i-(floor p v a+1)).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,width] at g
  rw [right _ _ _ i (by omega)]
  simp [Period.read]

end Rule30.QueueVeto.Frontier
