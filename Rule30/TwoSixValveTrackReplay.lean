import Rule30.TwoSixValveTrackSensors

/-!
Replay every lock test and phase capture through the fourteen
unit-speed paths. The jobs include their whole recording
intervals and the one- or two-tick stationary echoes.
-/
namespace Rule30.Two.Six.Valve.Track.Fleet
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)
open Log (address)

def refill (s : Board) (p : Paths) (u : Port) (n i t : Nat) :=
  if h : 0<i ∧ i≤n then
    window (requested s p n ⟨i-1,by omega⟩) t (2^(i-1)*u.copies)
  else u.ref

inductive Replay (s : Board) (p : Paths) : Port → List Job → Prop where
  | start (t : Nat) : Replay s p ⟨0,[],t⟩ []
  | more {u v : Port} {c e n i lag : Nat} {xs : List Job} {z : Line} {goal : Tape} :
      Replay s p u xs → Found s (u.width+n) z →
      First (test s p u n goal) (launch u z lag) v.now →
      v.width=u.width+i → v.ref=refill s p u n i v.now → (0<n ∧ n≤6 ∧ i≤n) →
      Replay s p v (⟨u.width+n,c,e,launch u z lag-u.ref.length,finish v⟩::xs)

variable {s : Board} {d b a n i lag m : Nat} {u v : Port} {z : Line}
variable {xs : List Job} {goal : Tape} {p : Paths}

theorem recorded (h : Calibrated s) (f : Found s (u.width+n) z)
    (e : v=claim s z u i v.now) (r : 0<n ∧ n≤6 ∧ i≤n)
    (y : First (check s z u n goal) (launch u z lag) v.now)
    (g : Serves s p ⟨u.width+n,b,a,launch u z lag-u.ref.length,finish v⟩) :
    First (test s p u n goal) (launch u z lag) v.now ∧
      v.width=u.width+i ∧ v.ref=refill s p u n i v.now := by
  have t (k : Nat) (l : launch u z lag≤k) (q : k≤v.now) :
      test s p u n goal k=check s z u n goal k :=
    g.test h f rfl (by simp only;omega) (by simp only [finish];omega) r.1 r.2.1
  have l := y.1
  refine ⟨⟨l,(t _ l (Nat.le_refl _)).trans y.2.1,
    fun k d f => (t _ d (Nat.le_of_lt f)).trans (y.2.2 _ d f)⟩,?_,?_⟩
  · rw [e];rfl
  rw [show v.ref=(claim s z u i v.now).ref from congrArg Port.ref e]
  by_cases c : 0<i
  · rw [refill,dif_pos ⟨c,r.2.2⟩]
    exact g.record h f rfl (by simp only;omega) (by simp only;rw [←e];omega) c r.2.2 r.2.1
  rw [show i=0 by omega]
  rfl

theorem replay (h : Calibrated s) (q : Journey s u d b a xs) (g : Covers s p xs) :
    Replay s p u xs := by
  induction q with
  | start => exact .start _
  | more _ f t y r _ _ _ ih =>
    obtain ⟨k,l,v⟩ := recorded h f y r t (g _ (.head _))
    exact .more (ih (fun _ a => g _ (.tail _ a))) f k l v r

theorem routes {w : List Bool} {P : Ray.Table m} {A : Machine m} {entry : Log.Entry m}
    (h : Calibrated s) (q : Run s w P entry i A) :
    ∃ xs paths, Journey s A.port (A.port.width+3)
      (address (Ray.ROM.length m) A.first) (address (Ray.ROM.length m) (A.first-(m+2))) xs ∧
      Covers s paths xs ∧ Replay s paths A.port xs ∧ ∀ j, Mux.Walk.UnitSpeed (paths j) := by
  obtain ⟨xs,p,e,u,t⟩ := feasible h q
  exact ⟨xs,p,e,u,replay h e u,t⟩

end Rule30.Two.Six.Valve.Track.Fleet
