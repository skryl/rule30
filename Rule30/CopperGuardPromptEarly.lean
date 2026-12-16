import Rule30.CopperGuardPromptWarning

/-!
A limitation on the interpretation of this synchronization.
A completed first reading already exists before the start of the
third command on every halting input of the comparator.
-/
namespace Rule30.Copper.GuardPrompt
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime

open Track.Fixed (source)
open Queue.Binary (bounds)

theorem appended (P v : Word) (b : Bool) :
    (state (Track.Shape.table P) (Weave.input (b::v)) 2).tape.length=
      (Weave.input (b::v)).length+10 := by
  let p := Track.Shape.table P
  let x := [!b,b]
  let y := List.replicate 6 false ++ Weave.input v
  let i : Code.Position p := ⟨0,p.positive⟩
  have e : Weave.input (b::v)=x++y := by cases b <;> rfl
  have l : (Code.emit (p:=p) i x).length=12 := by cases b <;> rfl
  rw [state,e]
  change (iterateSource CTS.next (⟨i,x++y⟩ : CTS.Config p) x.length).tape.length=_
  rw [Code.passBy,List.length_append]
  rw [show (x++y).length=x.length+y.length from List.length_append,l,show x.length=2 by rfl]
  omega

theorem enough {p : Program} {w : Word}
    (g : w.length+10≤(state p w 2).tape.length) : age 0 w+2≤elapsed p w 2 := by
  let v := (state p w 2).tape
  have f : w.length+3≤v.length := by dsimp [v];omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) f
  rw [show w.length+3=w.length+1+2 by omega,Nat.pow_add] at h
  have a := (bounds v).1
  have b := (bounds w).2
  change age 0 w+2≤age 2 v-age 0 w
  rw [age,age,Nat.pow_zero,Nat.one_mul]
  omega

theorem early (x y : Nat) : Contact (row x y) 0 (atTime x y 2) ↔
    Halts CTS.next CTS.halted (startState x y) := by
  have g : (tape x y).length+10≤(state source (tape x y) 2).tape.length := by
    have l := many x y
    rw [records] at l
    obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil
      (List.length_pos_iff.mp (by omega : 0<(data x y).length))
    rw [show tape x y=Weave.input (data x y) from rfl,e]
    exact Nat.le_of_eq (appended Track.Fixed.P v b).symm
  have r := interval source (age 0 (tape x y)) (reference y) 0 (atTime x y 2)
    (by rw [Nat.zero_add];exact Nat.mul_le_mul_left _ (enough g))
  rw [loaded_row]
  exact r.trans ((ordered compare 0 y y x).trans ((outcome x y).symm.trans
    (Track.Fixed.correct compare (start x y)).symm))

end Rule30.Copper.GuardPrompt
