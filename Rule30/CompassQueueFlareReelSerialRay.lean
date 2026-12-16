import Rule30.CompassQueueFlareReelSerial

/-!
Every data ray has its own independently chosen load date. Each control bit appears at its
assigned date and all later finite contacts, with the same two-contact polarity as Reel.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p : Nat} {x : Int} {y z : Row} {b : Bool}

def present (v : Word) (p : Nat) := List.ofFn fun i : Fin v.length =>
  decide (v.length+i.val≤p) && v[i.val]

theorem transfer (a : y x=(b ^^ z x)) (e : ∀u,x<u → y u=z u) (t : Nat) :
    run y t (x+↑t)=(b ^^ run z t (x+↑t)) := by
  induction t with
  | zero => simpa [run] using a
  | succ t ih =>
    have g : ∀u,x+1≤u → y u=z u := fun u l => e _ (by omega)
    rw [run,run,Rule30.step,Rule30.step,show x+↑(t+1:Nat)-1=x+↑t by omega,ih,
      east_run g (by omega),east_run g (by omega),localRule,localRule,Bool.xor_assoc]

theorem touch (l : i<v.length) (u : dateAt v.length i≤t) :
    timeline v (i+1) t (spot v.length i t)=
      (v[i] ^^ run (ground v.length) t (spot v.length i t)) := by
  let d := dateAt v.length i
  let x := whereAt v.length i
  let y := assign v i (timeline v i d)
  let z := run (ground v.length) d
  have e : ∀u,x<u → y u=z u := by
    intro q h
    rw [show y=assign v i (timeline v i d) by rfl,assigned (by unfold x at h;omega),
      eastern v i d (by unfold x whereAt at h;exact Int.le_of_lt h)]
  have a : y x=(v[i] ^^ z x) := by
    have j : timeline v i d x=z x := eastern _ _ _ (Int.le_refl _)
    unfold y
    rw [assign,List.getElem?_eq_getElem l,Option.getD_some]
    cases v[i]
    · rw [if_neg (by decide),j,Bool.false_xor]
    rw [if_pos rfl,Copy.flip,if_pos rfl,j,Bool.true_xor]
  have g := transfer a e (t-d)
  unfold z at g
  rw [←run_add,Nat.add_sub_of_le u,show x+↑(t-d:Nat)=spot v.length i t by
    unfold x whereAt d spot;omega] at g
  rw [timeline,if_neg (by omega)]
  exact g

theorem literal (l : i<v.length) (u : t≤range v.length) :
    trajectory v t (spot v.length i t)=
      ((decide (dateAt v.length i≤t) && v[i]) ^^ bit (166+40*↑t)) := by
  have a := spacing (by omega : i<i+1) v.length
  have g := margin l
  have z : run (ground v.length) t (spot v.length i t)=bit (166+40*↑t) := by
    rw [clear (by unfold spot;omega),Mill.Socket.orbit]
    exact same (by unfold spot slot;omega)
  rw [trajectory,western (by omega : i+1≤v.length) (by unfold spot;omega)]
  by_cases k : dateAt v.length i≤t
  · rw [touch l k,z,decide_eq_true k,Bool.true_and]
  rw [timeline,if_pos (by omega),eastern _ _ _ (Int.le_refl _),z,
    decide_eq_false k,Bool.false_and,Bool.false_xor]

theorem tapped (l : i<v.length) (u : p<2*v.length) (b : Bool) :
    let t := clockAt p b
    trajectory v t (spot v.length i t)=((decide (v.length+i≤p) && v[i]) ^^ (!b)) := by
  dsimp only
  rw [literal l (by unfold range clockAt;split <;> omega),
      show decide (dateAt v.length i≤clockAt p b)=decide (v.length+i≤p) by
        simp only [decide_eq_decide];unfold dateAt loadTime clockAt;split <;> omega]
  congr 1
  cases b
  · rw [same (j:=166+40*11) (by unfold clockAt;rw [if_neg (by decide)];omega)];decide
  rw [same (j:=166+40*22) (by unfold clockAt;rw [if_pos rfl];omega)];decide

theorem decoded (u : p<2*v.length) (b : Bool) :
    taps (trajectory v) v.length p b=present v p := by
  apply List.ext_getElem
  · simp [taps,present]
  intro i a c
  have l : i<v.length := by simpa [present] using c
  simp only [taps,List.getElem_ofFn,tapped l u,present]
  cases b <;> simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
