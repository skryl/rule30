import Rule30.MarchChoiceResult

namespace Rule30.MovingReel.March.Choice
open Mask (Gates plan)
open Log (Tape)
open Tap (ask drive)
open Toggle (frame boot)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {n k j : Nat} {a b q : Bool}

/-! A fixed finite observation list for a program on Fin m labels.
Each of three output slots has a separate physical channel for every
token, including the transparent blank. -/
open Rule30.Penta

def alphabet (m : Nat) : List (Slot (Fin m)) :=
  none :: (Counter.alphabet m).flatMap fun x=>
    [some (.base x),some (.relay x),some (.clear x)]

variable {m : Nat}

theorem covers (t : Slot (Fin m)) : t∈alphabet m := by
  cases t with
  | none => simp [alphabet]
  | some a =>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    cases a with
    | base x => exact ⟨x,Counter.member x,by simp⟩
    | relay x => exact ⟨x,Counter.member x,by simp⟩
    | clear x => exact ⟨x,Counter.member x,by simp⟩

def route (i : Fin 3) (t : Slot (Fin m)) : Probe (Fin m) :=
  ⟨i,fun a=>decide (a=t)⟩

def panel (m : Nat) : List (Probe (Fin m)) :=
  ([0,1,2] : List (Fin 3)).flatMap fun i=>(alphabet m).map (route i)

def port (m k : Nat) := (panel m)[k]?.getD (route 0 none)

theorem present (i : Fin 3) (t : Slot (Fin m)) :
    ∃k,k<(panel m).length ∧ (port m k).index=i ∧ ∀x,(port m k).bit x=true ↔ x=t := by
  have c : route i t ∈ panel m :=
    List.mem_flatMap.mpr ⟨i,(by decide : ∀j : Fin 3,j∈([0,1,2] : List (Fin 3))) i,
      List.mem_map.mpr ⟨t,covers t,rfl⟩⟩
  obtain ⟨k,h,e⟩ := List.mem_iff_getElem.mp c
  refine ⟨k,h,?_⟩
  simp [port,List.getElem?_eq_getElem h,e,route]

theorem three (p : Counter.Program (Fin m)) (u : Nat → Slot (Fin m))
    (q : Bool) (l : j<n) (i : Fin 3) (t : Slot (Fin m)) :
    let w := (panel m).length
    ∃k,k<w ∧ (raw (visit p (port m) w u) q (start w n) (start w j+k)=true ↔
      child p (status p u q j) (u j) i=t) :=
  bank p (port m) _ u q l i t (present i t)

end Rule30.MovingReel.March.Choice
