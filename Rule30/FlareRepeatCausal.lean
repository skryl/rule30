import Rule30.FlareRepeatVeto
import Rule30.WatchHeadCanalNeedleReject

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false

theorem vetoParse (k : Nat) (w : Word) :
    ¬Binary.parse (clock true) 1 (fun i => erase 29 (i+9)) k (true::w)=true := by
  have e : (clock true).E+9=age 1 [true] := by rfl
  apply Binary.noHead e
  rw [returnTap]
  constructor
  · dsimp only
    rw [physical,erase,Copy.flip,if_pos (by decide)]
    exact fun a => (Bool.not_eq_self _).mp a
  intro i l
  rw [physical]
  dsimp only
  rw [erase,Copy.flip,if_neg (by omega)];rfl

theorem supports :
    run (board true) 9 29=true ∧ run (board false) 9 29=false ∧
    run (board true) 9 23=true ∧ run (board false) 9 23=false := by
  refine ⟨(by simpa [returnTap] using child.2.2),?_,?_,?_⟩
  · exact ((top false).run 9 11).trans (by decide +kernel)
  · exact ((top true).run 9 5).trans (by decide +kernel)
  · exact ((top false).run 9 5).trans (by decide +kernel)

theorem splitKeys : run (board true) 6 26=true ∧ run (board true) 6 27=true ∧
    run (board false) 6 26=false ∧ run (board false) 6 27=false := by
  exact ⟨(Rounds.path (ready true) (top true) (show 6≤11 by decide) 17).trans (by decide),
    (Rounds.path (ready true) (top true) (show 6≤11 by decide) 18).trans (by decide),
    (Rounds.path (ready false) (top false) (show 6≤11 by decide) 17).trans (by decide),
    (Rounds.path (ready false) (top false) (show 6≤11 by decide) 18).trans (by decide)⟩

theorem afterSplit (i : Int) :
    run (board true) 6 i≠run (board false) 6 i ↔ i=26 ∨ i=27 := by
  by_cases g : i<9
  · have q (b : Bool) : run (board b) 6 i=bit (47+39*6+(i-9)) :=
      ((ready b).prefix 6 (by decide)).1 i g
    rw [q,q];simp [show i≠26 by omega,show i≠27 by omega]
  obtain ⟨m,rfl⟩ : ∃ m : Nat,i=site 0+↑m :=
    ⟨(i-9).toNat, by unfold site;omega⟩
  rw [Rounds.path (ready true) (top true) (by decide) m,
    Rounds.path (ready false) (top false) (by decide) m]
  have e : Rounds.walk (bits true) 6 ^^^ Rounds.walk (bits false) 6=2^17 ||| 2^18 :=
    by decide +kernel
  have a := congrArg (fun v : Nat => v.testBit m) e
  dsimp only at a
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at a
  rw [show ∀ u v : Bool,u≠v ↔ (u ^^ v)=true by decide,a,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  unfold site;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
