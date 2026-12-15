import Rule30.CompassQueueFlareNorCode

/-! The silent branch continues to launch actual Queue commands
indefinitely on the same physical row used by the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open CTS (next Config)
open Prefix (alarm)

def reached (m n : Nat) := run (code.row (tape m false)) (depth m+2*n)
def state (m u : Nat) := atStep (after m false) u
def readyAt (m u n : Nat) := (orbit m false).State (state m u) n

theorem activeMove {m u n : Nat} (a : readyAt m u n) :
    ∃ t,0<t ∧ (orbit m false).RawMove [0,0,4,1] ((orbit m false).row n) t ∧
      readyAt m (u+1) (n+t) := by
  obtain ⟨e,r⟩ := (orbit m false).rawTransition (loaded ..) a
  obtain ⟨t,h⟩ := e.mpr (live m u).1
  refine ⟨t,(r t h).1,h,?_⟩
  rw [readyAt,state,atStep,oneMore]
  exact (r t h).2

theorem beginsAt (m : Nat) : readyAt m 0 0 :=
  (orbit m false).start (w:=after m false) rfl

theorem recurring (m u : Nat) : ∃ n, u≤n ∧ readyAt m u n := by
  induction u with
  | zero => exact ⟨0,by omega,beginsAt _⟩
  | succ u ih =>
    obtain ⟨n,l,a⟩ := ih
    obtain ⟨t,h,_,b⟩ := activeMove a
    exact ⟨n+t,by omega,b⟩

theorem recurringRead (m i : Nat) :
    let c := orbit m false
    let s := state m (4*i+2)
    Writes s ∧ ∃ n≥4*i+2,
      (∃ j,j/3%4=2 ∧ c.parse (c.row n) j s.tape=true) ∧
      ¬c.Mark 4 1 (c.row n) ∧
      ∃ t,0<t ∧ c.RawMove [0,0,4,1] (c.row n) t ∧ readyAt m (4*i+2+1) (n+t) := by
  let c := orbit m false
  let s := state m (4*i+2)
  obtain ⟨n,l,a⟩ := recurring m (4*i+2)
  have p : Writes s := forever m i
  have q : ¬c.Mark 4 1 (c.row n) :=
    fun e => (live m _).2 ((c.mark (p:=target) a).mpr e)
  refine ⟨p,n,l,?_,q,activeMove a⟩
  obtain ⟨j,r,e⟩ := a
  have g : s.phase.val=2 := by
    have v : (if s.phase.val=2 then out else if s.phase.val=3 then [true] else [])=
        out := p.2
    split at v
    · assumption
    split at v <;> contradiction
  exact ⟨j,(congrArg Fin.val r).symm.trans g,(c.parsed e ..).mpr ⟨rfl,rfl⟩⟩

theorem foreverSilent (m n : Nat) : ¬alarm.eventually (reached m n) := by
  rw [Prefix.hears]
  exact unheard (suppressed m) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
