import Rule30.TwoSixValveLearnTest
import Rule30.TwoSixValveLearnScan

/-!
Lift the writer's job sequence to eight rotating timing and
target lanes. The other seven lanes (two operands and the
alarm) keep their existing trajectories. Earlier jobs keep
every observation when paths are extended.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Track (Port Found Line Valid First)
open Track.Fleet (Job Journey finish)

inductive Carried (s : Board) (p : Crew) : Port → List Job → Prop where
  | start (t : Nat) : Carried s p ⟨0,[],t⟩ []
  | more {u v : Port} {c e n i lag : Nat} {xs : List Job} {z : Line} {goal : Tape} :
      Carried s p u xs → Found s (u.width+n) z →
      First (Track.check s z u n goal) (Track.launch u z lag) v.now →
      v=Track.claim s z u i v.now → (0<n ∧ n≤6 ∧ i≤n) →
      Active s p u z n lag v.now →
      Carried s p v (⟨u.width+n,c,e,Track.launch u z lag-u.ref.length,finish v⟩::xs)

/-- Jobs are the recording intervals of the comparison proof.
Operational requests use only the widths and acceptance ticks. -/
inductive Replay (s : Board) (p : Crew) : Nat → Nat → List Job → Prop where
  | start (t : Nat) : Replay s p 0 t []
  | more {w a b t c e n i lag : Nat} {xs : List Job} {z : Cursor} {goal : Tape} {d : Nat} :
      Replay s p w a xs → Scan s (w+n) z →
      Request s p z w a lag n goal t → (0<n ∧ n≤6 ∧ i≤n) → a≤b → b≤t → t≤d →
      Replay s p (w+i) t (⟨w+n,c,e,b,d⟩::xs)

variable {s : Board} {p q : Crew} {u : Port} {d b a : Nat} {xs : List Job}

theorem Carried.change (g : Carried s p u xs)
    (e : ∀ j k, k≤u.now → q j k=p j k) : Carried s q u xs := by
  induction g with
  | start => exact .start _
  | more _ f y r l v ih =>
    have w := y.1
    unfold Track.launch at w
    refine .more (ih (fun _ _ t => e _ _ (by omega))) f y r l ?_
    intro j h a k b d
    rw [e _ _ d]
    exact v j h a k b d

theorem Carried.replay (h : Calibrated s) (g : Carried s p u xs) :
    Valid s u ∧ Replay s p u.width u.now xs := by
  induction g with
  | start => exact ⟨⟨h,rfl⟩,.start _⟩
  | @more u v c e n i lag _ z goal _ f y r l x ih =>
    have m : Track.Move s u lag n goal i v := ⟨z,f,v.now,y,r⟩
    obtain ⟨t,k,_⟩ := m.result ih.1 l.2.2
    have w := y.1
    unfold Track.launch at w
    refine ⟨t,?_⟩
    rw [k]
    exact .more ih.2 (discovered h f) (x.request ih.1 f y) l
      (by unfold Track.launch;omega) (by unfold Track.launch;omega) (by unfold finish;omega)

theorem realize (h : Calibrated s) (g : Journey s u d b a xs) :
    u.width≤d ∧ ∃ p, Carried s p u xs ∧ Park s p d u.now := by
  induction g with
  | start =>
    exact ⟨Nat.le_refl _,fun _ _ => 14,.start _,fun _ => (Track.parked 14).later (Nat.zero_le _)⟩
  | @more u v d b a c e n i lag xs z goal _ f y r l k _ _ ih =>
    obtain ⟨w,p,x,hp⟩ := ih
    obtain ⟨q,g,v',m⟩ := relocate h f hp w k l.1 l.2.1 y.1
    have u' : v.width=u.width+i := by rw [r];rfl
    exact ⟨by omega,q,.more (x.change g) f y r l v',m⟩

theorem routed (h : Calibrated s) (g : Journey s u d b a xs) :
    ∃ p, Carried s p u xs ∧ Replay s p u.width u.now xs ∧
      ∀ j, Mux.Walk.UnitSpeed (p j) := by
  obtain ⟨_,p,e,v⟩ := realize h g
  exact ⟨p,e,(e.replay h).2,fun j => (v j).1⟩

end Rule30.Two.Six.Valve.Learn
