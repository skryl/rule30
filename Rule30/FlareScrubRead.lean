import Rule30.FlareScrubReport

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

variable (l : Bool)

theorem advance (b : Bool) (k : Nat) (g : live loop [b] (k+1)) :
    let c := sender l b
    let n := date b k
    let s := tape b k
    Binary.State c s n ∧ Binary.parse c 1 (c.row n) k s.tape=true ∧
      ∃ t, 0<t ∧ (∀ d,Binary.Move c (Fast.shape loop) (c.row n) d ↔ d=t) ∧
        n+t=date b (k+1) ∧ Binary.State c (CTS.next s) (n+t) :=
  Binary.move (header l b) rfl g

theorem genuine : Binary.parse (sender l true) 1 ((sender l true).row 9) 1 [true]=true ∧
    (sender l true).tap 2+↑(9:Nat)=183 ∧ run (seed l true) 9 183=false := by
  have h := (advance l true 1 (ongoing 2)).2.1
  rw [marked,firstSteps.2.1] at h
  have z := (literal l true).2
  rw [atDate,childRay] at z
  exact ⟨h,by rw [childRay];rfl,z⟩

theorem reject (k : Nat) (u : Word) :
    ¬Binary.parse (sender l true) 1 (fun i => changedHead l (i+9)) k (true::u)=true := by
  have e : (sender l true).E+9=age 1 [true] := by rfl
  apply Binary.noHead e
  rw [childRay]
  constructor
  · dsimp only
    rw [atDate,changedHead,Copy.flip,if_pos (by decide)]
    exact fun a => (Bool.not_eq_self _).mp a
  intro i h
  rw [atDate]
  dsimp only
  rw [changedHead,Copy.flip,if_neg (by omega)];rfl

theorem sameChannel (t : Nat) (i : Int) (g : 179+↑t≤i) :
    run drop t i=run (seed false true) (5+t) i := by
  rw [run_add]
  apply light_cone
  intro j l h
  rw [drop,if_neg (by omega)]

theorem survivor : run drop 4 183=false ∧
    Binary.parse (sender true true) 1 (fun i => run drop 4 (i+9)) 1 [true]=true := by
  rw [restored]
  exact ⟨(genuine true).2.2,by
    have h := (genuine true).1
    change Binary.parse _ 1 (frame _ (1*9)) 1 [true]=true at h
    rw [Nat.one_mul] at h
    exact h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
