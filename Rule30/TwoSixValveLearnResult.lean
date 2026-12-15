import Rule30.TwoSixValveLearnRoutes

/-!
Combine the eight timing and target paths with the seven payload
paths. The acceptance history is unchanged. The measurement on
the last payload path is the two-counter alarm.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Track (Machine Port Path)
open Track.Fleet (Job Journey)
open Log (address)
open Rail (arity program source)
open Loader (incoming complete encoder)

abbrev Payload := Fin 7 → Path

def slot (q : Fin 7) : Track.Fleet.Lane := ⟨7+q.val,by omega⟩

def Reads (s : Board) (r : Payload) (xs : List Job) :=
  ∀ x, x∈xs → ∀ j t, x.lo≤t → t≤x.hi →
    r j t=Track.Fleet.point s x.depth x.base x.tag (slot j)

variable {m : Nat}

def Fired (s : Board) (A : Machine m) :=
  ∃ xs p r, Journey s A.port (A.port.width+3)
      (address (Ray.ROM.length m) A.first) (address (Ray.ROM.length m) (A.first-(m+2))) xs ∧
    Replay s p A.port.width A.port.now xs ∧ Reads s r xs ∧
    (∀ j, Mux.Walk.UnitSpeed (p j)) ∧ (∀ j, Mux.Walk.UnitSpeed (r j)) ∧
    Pipe.live s (r ⟨6,by decide⟩ A.port.now) A.port.now=true

def monitor (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Track.Run s w (program w m) (source w m) (n+1) u ∧ Fired s u

def event (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    monitor ⟨x,16+k⟩ (incoming x k) (arity (incoming x k)) n

variable {s : Board} {u : Port} {A : Machine m} {r : Payload}
variable {P : Ray.Table m} {c : Ray.State m} {n d b a : Nat} {xs : List Job}

theorem measured (h : Journey s u d b a xs) (e : Reads s r xs) (l : a<d) :
    r ⟨6,by decide⟩ u.now=s.tap a := by
  have f (x : Job) (g : x∈xs) (l : x.tag<x.depth) (t : Nat) (k : x.lo≤t) (w : t≤x.hi) :
      r ⟨6,by decide⟩ t=s.tap x.tag := by
    rw [e x g _ _ k w]
    change Track.Fleet.point s x.depth x.base x.tag ⟨13,by decide⟩=_
    rw [Track.Fleet.point,if_neg (by omega),Track.Fleet.flag l]
  cases h with
  | start => omega
  | more _ _ t _ _ _ _ _ =>
    have k := t.1
    exact f _ (.head _) l _ (by simp only;omega) (by simp only [Track.Fleet.finish];omega)

theorem physical {w : List Bool} {a q : Log.Entry m}
    (h : Calibrated s) (g : Track.Run s w P a n A) (l : Track.Encodes s A q) :
    Fired s A ↔ Track.Output s A true := by
  obtain ⟨_,b,j⟩ := l.record
  have y : address (Ray.ROM.length m) (A.first-(m+2))<A.port.width+3 := by
    rw [b.index,j]
    simp only [address,List.length_append]
    omega
  constructor
  · obtain ⟨z,f⟩ := b.known
    rintro ⟨xs,p,r,k,_,e,_,_,v⟩
    rw [measured k e y] at v
    exact ⟨z,f,by rw [Track.raw,f.1.taps h y];exact v⟩
  rintro ⟨z,f,v⟩
  obtain ⟨xs,w,k,e,t⟩ := Track.Fleet.feasible h g
  obtain ⟨p,_,d,r⟩ := routed h k
  refine ⟨xs,p,fun j => w (slot j),k,d,fun x a j => e x a (slot j),r,fun j => t _,?_⟩
  rw [Track.raw,f.1.taps h y] at v
  change Pipe.live s (w ⟨13,by decide⟩ A.port.now) A.port.now=true
  rw [k.last e y]
  exact v

theorem visible (P : Ray.Table m) (c : Ray.State m) (n : Nat) :
    event (encoder.row (Log.input P c)) n ↔
      Two.stopped P (iterateSource (Two.step P) c (n+1)) := by
  let w := Rail.key P (Finite.initial c)
  have h := Log.valid.initial c
  have e (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have y : Rail.key P (Finite.initial c)<+:w := List.prefix_rfl
  have t : monitor (Loader.seed w) w (arity w) n ↔ Track.test (Loader.seed w) w (arity w) n := by
    rw [Rail.number y h,monitor,Track.test,Rail.recover y h,Rail.original y h]
    have v := Loader.calibrated (Log.input P c)
    have r := Loader.headed (Log.input P c)
    refine exists_congr (fun u => ?_)
    constructor
    · rintro ⟨g,b⟩
      exact ⟨g,(physical v g (Track.represented (c:=c) v r g)).mp b⟩
    rintro ⟨g,b⟩
    exact ⟨g,(physical v g (Track.represented (c:=c) v r g)).mpr b⟩
  have l : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  rw [←Track.correct P c]
  change event (encoder.row w) n ↔ Track.observe (encoder.row w) n
  refine exists_congr (fun k => ?_)
  rw [e]
  by_cases d : k=w.length
  · rw [d,Loader.whole,l,t]
  have no : ¬complete (Loader.sampled (Loader.seed w) k)=true := fun g => d ((Loader.sharp h P k).mp g)
  exact iff_of_false (fun g => no g.1) (fun g => no g.1)

theorem physical_iff (P : Ray.Table m) (c : Ray.State m) :
    Halts (Two.step P) (Two.stopped P) c ↔ ∃ n, event (encoder.row (Log.input P c)) n := by
  rw [Track.equivalent,Track.alarm]
  exact exists_congr fun n => (Track.correct P c n).trans (visible P c n).symm

end Rule30.Two.Six.Valve.Learn
