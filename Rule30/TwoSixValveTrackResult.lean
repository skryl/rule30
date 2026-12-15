import Rule30.TwoSixValveTrackReplay

/-!
Read the alarm directly from the unit-speed fleet. The input
word and the program are recovered from one stationary channel
of the same finite Rule 30 source. Probe control and matching
remain external.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)
open Fleet (Paths Journey Covers Replay)
open Log (address Entry)
open Rail (arity program source)
open Loader (incoming complete encoder)

variable {m : Nat}

def Fired (s : Board) (A : Machine m) :=
  ∃ xs paths, Journey s A.port (A.port.width+3)
      (address (Ray.ROM.length m) A.first) (address (Ray.ROM.length m) (A.first-(m+2))) xs ∧
    Covers s paths xs ∧ Replay s paths A.port xs ∧ (∀ j, Mux.Walk.UnitSpeed (paths j)) ∧
    Fleet.sample s paths ⟨13,by decide⟩ A.port.now=true

def monitor (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Run s w (program w m) (source w m) (n+1) u ∧ Fired s u

def event (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    monitor ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

variable {s : Board} {u : Port} {A : Machine m} {a : Entry m}
variable {P : Ray.Table m} {c : Ray.State m} {n d b r : Nat} {p : Paths} {xs : List Fleet.Job}

theorem Fleet.Journey.last (h : Journey s u d b r xs) (e : Covers s p xs) (l : r<d) :
    p ⟨13,by decide⟩ u.now=s.tap r := by
  cases h with
  | start => omega
  | more _ _ t _ _ _ _ _ =>
    have k := t.1
    exact (e _ (.head _)).flag l (by simp only;omega) (by simp only [Fleet.finish];omega)

theorem physical {w : List Bool} (h : Calibrated s) (g : Run s w P a n A)
    {q : Entry m} (l : Encodes s A q) : Fired s A ↔ Output s A true := by
  obtain ⟨_,b,j⟩ := l.record
  have y : address (Ray.ROM.length m) (A.first-(m+2))<A.port.width+3 := by
    rw [b.index,j]
    simp only [address,List.length_append]
    omega
  constructor
  · obtain ⟨z,f⟩ := b.known
    rintro ⟨xs,p,k,e,_,_,v⟩
    rw [Fleet.sample,k.last e y] at v
    exact ⟨z,f,by rw [raw,f.1.taps h y];exact v⟩
  rintro ⟨z,f,v⟩
  obtain ⟨xs,p,k,e,r,t⟩ := Fleet.routes h g
  refine ⟨xs,p,k,e,r,t,?_⟩
  rw [raw,f.1.taps h y] at v
  rw [Fleet.sample,k.last e y]
  exact v

theorem visible (P : Ray.Table m) (c : Ray.State m) (n : Nat) :
    event (encoder.row (Log.input P c)) n ↔
      Two.stopped P (iterateSource (Two.step P) c (n+1)) := by
  let w := Rail.key P (Finite.initial c)
  have h := Log.valid.initial c
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : Rail.key P (Finite.initial c)<+:w := List.prefix_rfl
  have t : monitor (Loader.seed w) w (arity w) n ↔ test (Loader.seed w) w (arity w) n := by
    rw [Rail.number y h,monitor,test,Rail.recover y h,Rail.original y h]
    have v := Loader.calibrated (Log.input P c)
    have r := Loader.headed (Log.input P c)
    refine exists_congr (fun u => ?_)
    constructor
    · rintro ⟨g,b⟩
      exact ⟨g,(physical v g (represented (c:=c) v r g)).mp b⟩
    rintro ⟨g,b⟩
    exact ⟨g,(physical v g (represented (c:=c) v r g)).mpr b⟩
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  rw [←correct P c]
  change event (encoder.row w) n ↔ observe (encoder.row w) n
  refine exists_congr (fun k => ?_)
  rw [e]
  by_cases d : k=w.length
  · rw [d,Loader.whole,l,t]
  have no : ¬complete (Loader.sampled (Loader.seed w) k)=true := fun g => d ((Loader.sharp h P k).mp g)
  exact iff_of_false (fun g => no g.1) (fun g => no g.1)

theorem physical_iff (P : Ray.Table m) (c : Ray.State m) :
    Halts (Two.step P) (Two.stopped P) c ↔ ∃ n, event (encoder.row (Log.input P c)) n := by
  rw [equivalent,alarm]
  exact exists_congr fun n => (correct P c n).trans (visible P c n).symm

end Rule30.Two.Six.Valve.Track
