import Rule30.HiddenTileHollyNineDetector
import Rule30.CompassPeriod

/-! Release a stationary nine-phase register onto ordinary
period-101 stock after an arbitrary finite sequence. The terminal
launch is harmless for all nine possible arriving phases. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile
open HiddenTile.Holly (Phase Held cost load apply)
open HiddenTile.Holly.Home (cold)
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass (stock bit)
open Recurrent (frame)
open Fir (view)

def finish (c : Nat) := load (opcode c).pre (Launch low)
def Safe (x : Row) (c : Nat) (i : Phase) := c≤4 ∧ Held x (finish c) i
def duration (c : Nat) := 13*c+887
def shift (c : Nat) : Int := -754-6*↑c

variable {x y : Row} {i a : Phase} {c : Nat}

theorem costPre (q : c≤4) : cost (opcode c).pre=c :=
  (show ∀k : Fin 5,cost (opcode k.val).pre=k.val by decide) ⟨c,by omega⟩

theorem Safe.launch (g : Safe x c i) :
    Held (frame x c) (Launch low) (apply (opcode c).pre i) := by
  have h := Held.step (a:=(opcode c).pre) g.2
  rwa [costPre g.1] at h

theorem Safe.trigger (g : Safe x c i) :
    Trigger (view (run x (duration c)) (shift c)) (apply (opcode c).pre i) := by
  have b : start (frame x c)=view (run x (duration c)) (shift c) := by
    funext j
    rw [start,view,view,duration,resumed,shift]
    congr 1;omega
  rw [←b]
  exact HiddenTile.Holly.Home.Nine.launch g.launch

theorem Safe.blank (g : Safe x c i) (t : Nat) (l : 700≤t) (u : t<710) :
    run x t sensor=false := by
  have q := g.1
  have a := (sent (y:=cold low) g.launch).base
  let r := t-13*(c+19)
  let j := sensor+6*↑(c+19:Nat)
  have e : run (frame (frame x c) 19) r j=run (fun _ => false) r j := by
    apply light_cone
    intro k b d
    unfold j sensor r at b d
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [b,←Recurrent.frame_add] at e
  rw [show t=13*(c+19)+r by unfold r;omega,resumed]
  exact e

theorem Safe.stock (g : Safe x c i) (t : Nat) (j : Int) (h : j≤sensor) :
    run x (duration c+t) j=Rotor.Front.Pair.Compass.stock (66+t) (j-shift c-↑t) := by
  have z := g.trigger.west t (j-shift c) (by have := g.1;unfold shift sensor at *;omega)
  rwa [Fir.view_run,view,←run_add,stockAt,show shift c + (j - shift c)=j by omega] at z

theorem Safe.permanent (g : Safe x c i) (t : Nat) :
    run x (952+t) sensor=rhythm c t := by
  have q := g.1
  rw [show 952+t=duration c+(65-13*c+t) by unfold duration;omega,
    g.stock _ _ (Int.le_refl _),rhythm,Rotor.Front.Pair.Compass.stock]
  apply bit.same
  unfold sensor shift
  omega

theorem Safe.early (g : Safe x c i) (h : Safe y c a) (t : Nat) (l : t≤952) :
    run x t sensor=run y t sensor := by
  have q := g.1
  by_cases b : t<13*(c+19)
  · apply light_cone
    intro j _ e
    unfold sensor at e
    rw [g.2.base _ (by omega),h.2.base _ (by omega)]
  have v := (sent (y:=cold low) g.launch).base
  have r := (sent (y:=cold low) h.launch).base
  obtain ⟨w,e⟩ := Nat.exists_eq_add_of_le (show 13*(c+19)≤t by omega)
  rw [e,resumed,resumed y,Recurrent.frame_add,Recurrent.frame_add y]
  apply light_cone
  intro j _ z
  unfold sensor at z
  rw [v _ (by omega),r _ (by omega)]

theorem Safe.same (g : Safe x c i) (h : Safe y c a) (t : Nat) :
    run x t sensor=run y t sensor := by
  by_cases l : t≤952
  · exact g.early h t l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 952≤t by omega)
  rw [g.permanent,h.permanent]

end Rule30.ForwardLoom.Selvedge
