import Rule30.CompassQueueFlareReelShield

/-! On every contact of both passes, all slots simultaneously have their literal values or their complements. The light-cone argument uses the left-permutive update on the moving ray through each slot. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t r p : Nat} {x : Int}

theorem eastern (h : i<v.length) (t : Nat) (y : Row)
    (a : spot v.length i t+↑j<x) (b : x+↑j≤spot v.length i t+2*↑(range v.length)) :
    run (inject v t y) j x=run y j x := by
  induction j generalizing x with
  | zero =>
    rw [run,run,inject,if_neg (by rw [after h (by omega) (by omega)];decide)]
  | succ j ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega) (by omega),
      ih (by omega) (by omega),ih (by omega) (by omega)]

theorem transfer (h : i<v.length) (t : Nat) (y : Row) (u : j≤range v.length) :
    run (inject v t y) j (spot v.length i t+↑j)=(v[i] ^^ run y j (spot v.length i t+↑j)) := by
  induction j with
  | zero =>
    rw [run,run,Int.natCast_zero,Int.add_zero,inject,here h]
    cases v[i] <;> simp
  | succ j ih =>
    rw [run,run,Rule30.step,Rule30.step,show spot v.length i t+↑(j+1:Nat)-1=
        spot v.length i t+↑j by omega,
      ih (by omega),eastern h t y (by omega) (by omega),eastern h t y (by omega) (by omega),
      localRule,localRule,Bool.xor_assoc]

theorem data (h : i<v.length) (u : t≤range v.length) :
    path v r t (spot v.length i t)=
      ((decide (loadTime r≤t) && v[i]) ^^ bit (166+40*↑t)) := by
  have g := margin h
  have a : run (ground v.length) t (spot v.length i t)=bit (166+40*↑t) := by
    rw [clear (by unfold spot;omega),Mill.Socket.orbit]
    exact same (by unfold spot slot;omega)
  rw [path]
  split
  · rw [decide_eq_false (by omega : ¬loadTime r≤t),Bool.false_and,Bool.false_xor,a]
  rw [begin,show spot v.length i t=spot v.length i (loadTime r)+↑(t-loadTime r:Nat) by
      unfold spot;omega,
    transfer h _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega),
    show spot v.length i (loadTime r)+↑(t-loadTime r:Nat)=spot v.length i t by unfold spot;omega,
    decide_eq_true (by omega : loadTime r≤t),Bool.true_and,a]

theorem read (h : i<v.length) (u : p<2*v.length) (b : Bool) :
    let t := clockAt p b
    path v r t (spot v.length i t)=((decide (r≤p) && v[i]) ^^ (!b)) := by
  dsimp only
  rw [data h (by unfold range clockAt;split <;> omega),
    show decide (loadTime r≤clockAt p b)=decide (r≤p) by
      simp only [decide_eq_decide];unfold loadTime clockAt;split <;> omega]
  congr 1
  cases b
  · rw [same (j:=166+40*11) (by unfold clockAt;rw [if_neg (by decide)];omega)];decide
  rw [same (j:=166+40*22) (by unfold clockAt;rw [if_pos rfl];omega)];decide

theorem at_write (h : i<v.length) (u : r≤2*v.length) :
    let t := loadTime r
    run (ground v.length) t (spot v.length i t)=false ∧
    path v r t (spot v.length i t)=v[i] := by
  dsimp only
  have g := margin h
  constructor
  · rw [clear (by unfold spot loadTime;unfold range at g;omega),Mill.Socket.orbit,
      same (j:=166) (by unfold spot slot loadTime;omega)]
    decide
  rw [data h (by unfold range loadTime;omega),
    same (j:=166) (by unfold loadTime;omega),decide_eq_true (Nat.le_refl _),
    Bool.true_and,show bit 166=false by decide,Bool.xor_false]

theorem synchronous (u : p<2*v.length) (b : Bool) (r : Nat) :
    signal v r (clockAt p b)=false := by
  have q : clockAt p b≤range v.length := by unfold clockAt range;split <;> omega
  have g := margin (show 0<v.length by omega)
  by_cases h : true ∈ v
  · by_cases a : r≤2*v.length
    · rw [quiet h a _,clock,same (j:=40) (by unfold clockAt;split <;> omega)];decide
    rw [signal,path,if_pos (by unfold loadTime;unfold range at q;omega),
      clear (by unfold slot at g;omega),Mill.Socket.orbit,
      same (j:=40) (by unfold clockAt;split <;> omega)];decide
  rw [signal,empty_path h,clear (by unfold slot at g;omega),Mill.Socket.orbit,
    same (j:=40) (by unfold clockAt;split <;> omega)];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
