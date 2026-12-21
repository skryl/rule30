import Rule30.ComplexityGap

/-! Finite initialization between a fixed period-28 left background
and a blank right background. One cell supplies the initial value
of the accumulator, independently of the chosen pulse train. -/
namespace Rule30.Complexity.Gap
open Carrier
set_option maxHeartbeats 4000000
set_option Elab.async false

def wire (s : Stream) (t : Nat) : Commands.Op :=
  (control (s (t+1)) (s (t+2)) (s (t+3)) (s (t+4)),false)
def tape (s : Stream) (n : Nat) := (List.range n).map (wire s)

def board (s : Stream) (n : Nat) (u : Bool) : Row := fun i =>
  if i≤0 then Commands.program (tape s (n+1)) 0 i
  else if i≤9 then view s 0 u (i.toNat+1) else false

theorem length (s : Stream) (n : Nat) : (tape s n).length=n := by simp [tape]

theorem start (s : Stream) (n : Nat) (u : Bool) :
    Agree 0 (board s n u) (Commands.program (tape s (n+1)) 0) :=
  fun _ h => if_pos h

theorem ends (s : Stream) (n : Nat) (u : Bool) :
    (∀i : Nat,28*(n+1)≤i → board s n u (-↑i)=background (-↑i)) ∧
      ∀i,9<i → board s n u i=false := by
  constructor
  · intro i h
    rw [start s n u _ (by omega)]
    simpa [Commands.edge,ray,run] using Commands.tail (tape s (n+1)) 0 i (by rw [length];exact h)
  intro i h
  rw [board,if_neg (by omega),if_neg (by omega)]

theorem loaded (s : Stream) (n : Nat) (u : Bool) (t : Nat) (l : t≤n) :
    Guard (board s n u) s t := by
  let tail := (List.range (n-t)).map (fun i => wire s (t+1+i))
  have q : tape s (n+1)=tape s t ++ wire s t :: tail := by
    rw [show n+1=t+1+(n-t) by omega]
    simp [tape,tail,List.range_add,List.range_succ,Function.comp_def]
  have g := start s n u
  rw [q] at g
  have e := (Commands.split (tape s t) (wire s t::tail) g).1
  rw [length,Commands.program] at e
  have k := Commands.prepared (wire s t) (Commands.program tail (0+t+1)) 0
  rw [Commands.back,Commands.pair] at k
  rw [Guard,e _ (by decide),e _ (by decide)]
  exact ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩

theorem ready (s : Stream) (n : Nat) (u : Bool) : Section (board s n u) s 0 u := by
  intro i b
  have g := loaded s n u 0 (by omega)
  match i with
  | 0 => exact g.1
  | 1 => exact g.2
  | i+2 =>
    change board s n u _=_
    rw [board,if_neg (by omega),if_pos (by omega)]
    congr 1
    omega

theorem physical (s : Stream) (g : Legal s) (n : Nat) (u : Bool) (t : Nat) (l : t≤n) :
    let x := board s n u
    ray x t 4=s t ∧ ray x t 6=s t ∧ ray x t 7=s t ∧ ray x t 8=false ∧
    ray x t 9=total s u t ∧ ray x (t+1) 9=(total s u t ^^ s t) :=
  read (ready s n u) g (fun i h => loaded s n u i (Nat.le_trans h l))

end Rule30.Complexity.Gap
