import Rule30.TrackSpoolSpindleReelGate

/-!
Compile arbitrary finite lists of rereads. A common stock works for
both live values. The final carrier has the original orientation and
can trigger more commands without any further input copies.
-/
namespace Rule30.TrackSpool.Spindle
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter)
open Burst (Symbol)
open Ruler (frame)
set_option maxHeartbeats 3000000

namespace StripPlan

theorem agree (ps qs : List Part) (n : Nat) (l : n<width ps) :
    bits (ps++qs) n=bits ps n := by
  induction ps generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero n l)
  | cons p ps ih =>
    have e (i : Nat) (r : i≤width ps) :
        state p (bits (ps++qs)) i=state p (bits ps) i := by
      induction i with
      | zero => rfl
      | succ i hi =>
        rw [state,state,hi (by omega),ih i (by omega)]
    rw [width] at l
    rw [List.cons_append,bits,bits,before,before]
    split
    · rfl
    rw [e _ (by omega),ih _ (by omega)]

theorem Ready.take {x : Row} {j : Int} {ps qs : List Part}
    (h : Ready x j (ps++qs)) : Ready x j ps := by
  intro i l
  exact (h i (by rw [width_append];omega)).trans (agree ps qs i l)

end StripPlan

namespace Reel

def program (live : Bool) (u : List Op) := u.flatMap (parts live)
def Loaded (x : Row) (j : Int) (a : Symbol) (u : List Op) :=
  Letter x j (a.map Bool.not) ∧ StripPlan.Ready x j (program a.isSome u)
def date (n : Nat) := 24*n
def line (j : Int) (n : Nat) := j-39*↑n
def ys (x : Row) (j : Int) (n : Nat) := Burst.stream spotY x j n
def zs (x : Row) (j : Int) (n : Nat) := Burst.stream Burst.spotZ x j n

theorem length (live : Bool) (u : List Op) : StripPlan.width (program live u)=39*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [program,List.flatMap_cons,StripPlan.width_append,
      show StripPlan.width (parts live a)=39 from rfl,←program,ih,List.length_cons]
    omega

theorem next (j : Int) (n : Nat) : line j (n+1)=line (j-39) n := by
  unfold line;omega

variable {x : Row} {j : Int} {a : Symbol} {o : Op} {u v w : List Op}

theorem Loaded.step (h : Loaded x j a (o::u)) :
    spotY x j=y a o ∧ Burst.spotZ x j=z a o ∧ Loaded (frame x 24) (j-39) a u := by
  obtain ⟨l,s⟩ := h
  rw [program,List.flatMap_cons] at s
  exact action l s

theorem Loaded.run (h : Loaded x j a (u++v)) :
    ys x j u.length=u.flatMap (y a) ∧
    zs x j u.length=u.flatMap (z a) ∧
    Loaded (frame x (date u.length)) (line j u.length) a v := by
  induction u generalizing x j with
  | nil =>
    simp only [List.nil_append] at h
    refine ⟨rfl,rfl,?_⟩
    simpa [date,line,Ruler.origin] using h
  | cons t ts ih =>
    rw [List.cons_append] at h
    obtain ⟨e,f,d⟩ := h.step
    obtain ⟨b,c,g⟩ := ih d
    rw [List.length_cons,ys,zs,Burst.stream,Burst.stream,e,f,←ys,←zs,b,c,List.flatMap_cons,
      List.flatMap_cons,show date (ts.length+1)=24+date ts.length by unfold date;omega,
      Ruler.add,next]
    exact ⟨rfl,rfl,g⟩

theorem Loaded.atPass (h : Loaded x j a (u++v++w)) :
    let s := frame x (date u.length)
    let k := line j u.length
    ys s k v.length=v.flatMap (y a) ∧ zs s k v.length=v.flatMap (z a) ∧
    Loaded (frame s (date v.length)) (line k v.length) a w := by
  rw [List.append_assoc] at h
  exact h.run.2.2.run

end Reel
end Rule30.TrackSpool.Spindle
