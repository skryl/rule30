import Rule30.CompassQueueFlareNorLive

/-! A simulation with a literal stationary detector. At the end of
the prepared prefix the physical Queue itself promotes the head.
It goes on making four-symbol writes forever on the negative tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open CTS (next Config halted)
open Pulse (Word)
open Prefix (alarm)

inductive Rel : Config program → Row → Prop
  | prior (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m) :
      Rel (atStep (tape m b) u) (run (code.row (tape m b)) u)
  | pending (n : Nat) (v : Word) : Rel (start (true::true::v)) (board n (true::true::v))
  | promoted (n : Nat) (v : Word) : Rel (next (start (true::true::v)))
      (run (board n (true::true::v)) 2)
  | cycle (m u n : Nat) (h : readyAt m u n) : Rel (state m u) (reached m n)
  | short (b : Bool) : Rel (start [b]) (board 0 [b])
  | firstTwo : Rel (start [true,false]) (board 0 [true,false])
  | lastZero : Rel (next (start [true,false])) (run (board 0 [true,false]) 2)
  | vacant {s : Config program} {x : Row} : halted s → ¬rings x → Rel s x

theorem finish {s : Config program} {x : Row} (a : Rel s x) (h : target.marked s) :
    alarm.eventually x := by
  rw [Prefix.hears]
  cases a with
  | prior m b u l =>
    cases b
    · exact False.elim ((endless m u).2 h)
    exact False.elim (((generated m).1 _ l).2 h)
  | pending _ _ | short _ | firstTwo => have e : (0:Nat)=1 := congrArg Fin.val h.1;omega
  | promoted n v => exact (contrast n v []).1.rings
  | cycle m u n _ => exact False.elim ((live m u).2 h)
  | lastZero => have e : some false=some true := h.2;contradiction
  | vacant e _ => exact False.elim (Queue.silent (p:=target) e 0 h)

private theorem continueAt {m u n : Nat} (a : readyAt m u n) :
    ∃ k : Nat, 0<k ∧ Rel (next (state m u)) (run (reached m n) k) ∧
      ∀ j<k, ¬alarm.fires (run (reached m n) j) := by
  obtain ⟨t,p,_,z⟩ := activeMove a
  refine ⟨2*t,by omega,?_,fun j _ h => foreverSilent _ _ ⟨j,h⟩⟩
  rw [state,atStep,←oneMore,reached,←run_add,Nat.add_assoc,←Nat.mul_add]
  exact .cycle m (u+1) (n+t) z

private theorem expose (n : Nat) (v : Word) :
    ∃ k : Nat, 0<k ∧ Rel (next (start (true::true::v))) (run (board n (true::true::v)) k) ∧
      ∀ j<k, ¬alarm.fires (run (board n (true::true::v)) j) :=
  ⟨2,by decide,.promoted n v,fun j hj e =>
    (sent n (w:=true::true::v) rfl).2 _ (by omega) ((Prefix.fires _).mp e)⟩

theorem advance {s : Config program} {x : Row} (a : Rel s x) (h : ¬target.marked s) :
    ∃ k : Nat, 0<k ∧ Rel (next s) (run x k) ∧ ∀ j<k, ¬alarm.fires (run x j) := by
  cases a with
  | prior m b u l =>
    rcases Nat.lt_or_eq_of_le l with g|rfl
    · refine ⟨1,by decide,?_,?_⟩
      · rw [atStep,←oneMore,←run_add]
        exact .prior m b (u+1) g
      intro j hj
      rw [←run_add]
      exact quiet _ _ _ (by omega)
    rw [(arrival m b).1]
    cases b with
    | false => exact continueAt (beginsAt m)
    | true => rw [arrived];exact expose _ (written (m+1))
  | pending n v => exact expose n v
  | promoted _ _ => exact False.elim (h ⟨rfl,rfl⟩)
  | cycle m u n z => exact continueAt z
  | short b =>
    have z : ¬rings (board 0 [b]) := silent _ (by simp [Success])
    refine ⟨if b then 2 else 6,by cases b <;> decide,.vacant (by cases b <;> rfl)
      (unheard z _),fun j _ v => z ⟨j,(Prefix.fires _).mp v⟩⟩
  | firstTwo =>
    have z : ¬rings (board 0 [true,false]) := silent _ (by decide)
    exact ⟨2,by decide,.lastZero,fun j _ v => z ⟨j,(Prefix.fires _).mp v⟩⟩
  | lastZero =>
    have z : ¬rings (run (board 0 [true,false]) 2) := unheard (silent _ (by decide)) _
    exact ⟨48,by decide,.vacant rfl (unheard z _),fun j _ v => z ⟨j,(Prefix.fires _).mp v⟩⟩
  | vacant e f =>
    rw [show next s=s by rw [next,e]]
    exact ⟨1,by decide,.vacant e (unheard f _),fun j _ v => f ⟨j,(Prefix.fires _).mp v⟩⟩

def simulation : Simulation (@next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem localized (m : Nat) (b : Bool) :
    Halts next target.marked (start (tape m b)) ↔ alarm.eventually (code.row (tape m b)) :=
  simulation.correct (Rel.prior m b 0 (Nat.zero_le _))

def supported (w : Word) :=
  w=[] ∨ (∃ b,w=[b]) ∨ w=[true,false] ∨
    (∃ v,w=true::true::v ∧ w.length<9) ∨ ∃ m b,w=tape m b

theorem correct (w : Word) (h : supported w) :
    Halts next target.marked (start w) ↔ alarm.eventually (code.row w) := by
  rcases h with rfl|⟨b,rfl⟩|rfl|⟨v,rfl,l⟩|⟨m,b,rfl⟩
  · rw [direct _ (by decide)]
    exact simulation.correct (Rel.vacant rfl (silent _ (by decide)))
  · rw [direct _ (by simp)]
    exact simulation.correct (Rel.short b)
  · rw [direct _ (by decide)]
    exact simulation.correct Rel.firstTwo
  · rw [direct _ l]
    exact simulation.correct (Rel.pending 0 v)
  exact localized m b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
