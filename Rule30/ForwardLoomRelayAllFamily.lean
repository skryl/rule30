import Rule30.ForwardLoomRelayAllAlarm

/-! On the original unbounded Relay family this very same encoding
keeps the launcher's exact tape. Its two branches agree on every
lower cell. The actual generated promotion decides the final alarm. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (tape depth)

theorem opening (m : Nat) (b : Bool) :
    level (tape m b)=m ∧ firstBit (tape m b)=b ∧ phase 0 (tape m b)=1 := by
  refine ⟨?_,rfl,?_⟩
  · rw [level,Relay.length,depth];omega
  apply Fin.ext
  rw [phase]
  dsimp only
  rw [Relay.length,depth]
  simp [show (1:Fin 3).val=1 by decide]

theorem original (m : Nat) (b : Bool) : launcher (tape m b)=tape m b := by
  rw [launcher,(opening m b).1,(opening m b).2.1]

theorem last (w : Word) (a : Bool) : complement (w++[a])=w++[!a] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append,List.cons_append]
    have z (z : Word) (h : z≠[]) : complement (b::z)=b::complement z := by
      cases z
      · contradiction
      rfl
    rw [z _ (by simp),ih]

def middle (m : Nat) := [false,true]++Relay.copies m

theorem common (m : Nat) (b : Bool) :
    ops (tape m b)=Switch.build (id::test 1 (middle m++[true]) true) := by
  have e : tape m b=b::(middle m++[!b]) := rfl
  have q := (opening m b).2.2
  rw [e] at q ⊢
  rw [ops,plan,q,branch,if_neg (by decide),if_pos rfl,rest]
  cases b
  · rfl
  rw [if_pos rfl,last];rfl

theorem same (m : Nat) (b : Bool) : ops (tape m b)=ops (tape m true) := by
  rw [common,common]

def path (m : Nat) := ops (tape m true)

theorem aligned (m : Nat) (b : Bool) :
    code.row (tape m b)=Feed.row (path m) m b := by
  rw [placed,(opening m b).1,(opening m b).2.1,same];rfl

theorem lower (m : Nat) (i : Int) (e : i<Feed.coord (path m) m 9) :
    code.row (tape m true) i=code.row (tape m false) i := by
  rw [aligned,aligned,Feed.row,Feed.row,Feed.placed,Feed.placed,
    Feed.lower _ (by dsimp [Feed.delay,Toggle.due];omega) (Feed.relay _ _) i e,
    Feed.lower _ (by dsimp [Feed.delay,Toggle.due];omega) (Feed.relay _ _) i e]

theorem upper (m : Nat) (b : Bool) (t : Nat) (h : t≤Feed.delay m) (i : Int) (e : 8≤i) :
    run (code.row (tape m b)) t (Feed.coord (path m) m i)=run (Relay.code.row (tape m b)) t i := by
  rw [aligned,Feed.prelude _ _ _ h i e];rfl

theorem changed (m : Nat) :
    let w := tape m true
    let i := Feed.coord (path m) m (Feed.tap m)
    Prefix.alarm.eventually (code.row w) ∧
    ¬Prefix.alarm.eventually (Copy.flip (run (code.row w) (Feed.promotion m)) i) := by
  dsimp only
  rw [exact,aligned]
  constructor
  · exact (Feed.sourceBit m true).mpr rfl
  change ¬Prefix.alarm.eventually (Feed.edit (path m) m)
  rw [Feed.diagnostic,←aligned,exact]
  exact fun h => (by decide : false≠true) ((Feed.sourceBit m false).mp h)

theorem fixed (m : Nat) (b : Bool) :
    (∀ j≤m, Relay.WritesPair (Relay.atStep (tape m b) (3*j+2))) ∧
    (Prefix.alarm.eventually (code.row (tape m b)) ↔ b=true) :=
  ⟨Relay.writes m b,(exact _).trans (Feed.sourceBit m b)⟩

end Rule30.ForwardLoom.RelayAll
