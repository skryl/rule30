import Rule30.LampStopOctaveLookupMachine

/-!
Counterfactual continuation from a single-cell edit. Remaining stations
still give first reports after the intervention, including at site zero.
The date can change. The observer does not have to know that date.
-/
namespace Rule30.LampStop.Octave.Lookup
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (Cmd space time value Live code remain)
open Tally (Placed mark)

variable {x : Row} {d : Bool} {v u : List Stage} {i j : Int} {a w : List Cmd}

private theorem first (s : Stage) (u : List Stage) (d : Bool) :
    ∃w,hop s u d=.bare::w := by
  unfold hop
  cases h : s.data with
  | nil =>
    rw [show s.address d=0 by simp [Stage.address,h,index],weights,book,line,List.nil_append,
      List.nil_append]
    exact ⟨_,rfl⟩
  | cons b y =>
    have p : 0<pitch u := by cases u <;> rw [pitch] <;> omega
    rw [weights,weight,show pitch u*91=pitch u*91-1+1 by omega,repeatBlock]
    exact ⟨_,rfl⟩

private theorem read (h : Live x (j-519) d ((.bare::a)++w)) (l : i+535<j)
    (f : ↑(space (.bare::a))-↑(time d (.bare::a))=j-i) :
    Path.Report x i (time d (.bare::a)) (value d (.bare::a)) := by
  obtain ⟨z,e⟩ := h.1.exit
  have r : Bridge.Arrival x (j-519) 531 (Tap.out d) (Tap.delay d) :=
    ⟨e,z,by cases d <;> decide⟩
  have q : Placed x (j-519) 531 (.sample::remain (a++w)) := h.2
  rw [←Wander.rotate,(Wander.algebra d a w).2.2.2.2.1,List.append_assoc,Wander.rotate w,
    show Tally.Section.sample::remain w=[.sample]++remain w by rfl,←List.append_assoc] at q
  have t : Tap.delay d+mark (Tap.out d)=Cmd.bare.ticks d := by cases d <;> rfl
  have b : Tap.value (Tap.out d)=Cmd.bare.apply d := by cases d <;> rfl
  rw [space,show Cmd.bare.space=1194 by rfl] at f
  have g := Wander.station r (Wander.take q) (r:=time d (.bare::a)) (by rw [t,b,time])
    (i:=i) (by omega) (by omega)
  rwa [b] at g

theorem Active.report (h : Active x (v++u) d) (q : v≠[]) :
    Path.Report x (stations u) (time d (trail v u d)) (compute v d) := by
  obtain ⟨w,a⟩ := h
  obtain ⟨z,e⟩ := split_program v u d
  rw [e,List.append_assoc,List.append_assoc] at a
  obtain ⟨s,v,rfl⟩ := List.exists_cons_of_ne_nil q
  obtain ⟨r,g⟩ := first s (v++u) d
  have l : stations u+535<stations ((s::v)++u) := by
    have b := before v u
    have c : 0≤(↑(pitch (v++u)):Int)*(3094*(92*↑s.data.length)) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [List.cons_append,stations]
    omega
  have f := travel (s::v) u d
  rw [←f.result]
  rw [trail,g,List.cons_append] at f a ⊢
  exact read a l f.distance

theorem Active.after (h : Active x u d) (q : u≠[]) (b : Bool) :
    Path.Report (put x (stations u) b) 0 (time b (trail u [] b)) (compute u b) :=
  Active.report (u:=[]) (v:=u) (by simpa using h.set b) q

theorem edit (i : Fin 8) (ops : List Op) (f : Fin 8 → Bool) (v u : List Stage)
    (q : u≠[]) :
    let d := f (execute ops i)
    let s := dispatch ops f
    let x := load i s (v++u)
    let r := date (elapsed s) v u d
    Path.Report x (stations u) r (compute v d) ∧
    (∀b,Path.Report (put (run x r) (stations u) b) 0 (time b (trail u [] b)) (compute u b)) := by
  let d := f (execute ops i)
  have e : execute (dispatch ops f) i=pin d := by rw [dispatch,execute_append,correct]
  obtain ⟨a,b⟩ := station i (dispatch ops f) v u e
  exact ⟨a,b.after q⟩

end Rule30.LampStop.Octave.Lookup
