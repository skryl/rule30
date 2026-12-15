import Rule30.CompassQueueFlareSwitchMove

/-! The silent branch continues to launch actual Queue commands
indefinitely on the same physical row used by the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open CTS (next Config)
open Relay (after copies tape)
open Prefix (alarm)

def reached (m n : Nat) := run (code.row (tape m false)) (depth m+2*n)
def state (m u : Nat) := atStep (copies (m+1)) u
def readyAt (m u n : Nat) := (large m false).State (state m u) n

theorem activeMove {m u n : Nat} (a : readyAt m u n) :
    ∃ t,0<t ∧ (large m false).RawMove [1,0,2] ((large m false).row n) t ∧
      readyAt m (u+1) (n+t) := by
  obtain ⟨e,r⟩ := (large m false).rawTransition (loaded ..) a
  obtain ⟨t,h⟩ := e.mpr (live m u).1
  refine ⟨t,(r t h).1,h,?_⟩
  rw [readyAt,state,atStep,oneMore]
  exact (r t h).2

theorem beginsAt (m : Nat) : readyAt m 0 0 :=
  (large m false).start (w:=after m false) rfl

theorem recurring (m u : Nat) : ∃ n, u≤n ∧ readyAt m u n := by
  induction u with
  | zero => exact ⟨0,by omega,beginsAt _⟩
  | succ u ih =>
    obtain ⟨n,l,a⟩ := ih
    obtain ⟨t,h,_,b⟩ := activeMove a
    exact ⟨n+t,by omega,b⟩

theorem recurringRead (m i : Nat) :
    let c := large m false
    let s := state m (3*i+2)
    WritesPair s ∧ ∃ n≥3*i+2,
      (∃ j,j/3%3=2 ∧ c.parse (c.row n) j s.tape=true) ∧
      ¬c.Mark 3 1 (c.row n) ∧
      ∃ t,0<t ∧ c.RawMove [1,0,2] (c.row n) t ∧ readyAt m (3*i+2+1) (n+t) := by
  let c := large m false
  let s := state m (3*i+2)
  obtain ⟨n,l,a⟩ := recurring m (3*i+2)
  have p : WritesPair s := forever m i
  have q : ¬c.Mark 3 1 (c.row n) :=
    fun e => (live m _).2 ((c.mark (p:=target) a).mpr e)
  refine ⟨p,n,l,?_,q,activeMove a⟩
  obtain ⟨j,r,e⟩ := a
  have g : s.phase.val=2 := by
    have v : (if s.phase.val=2 then [false,true] else if s.phase.val=0 then [true] else [])=
        [false,true] := p.2
    split at v
    · assumption
    split at v <;> contradiction
  exact ⟨j,(congrArg Fin.val r).symm.trans g,(c.parsed e ..).mpr ⟨rfl,rfl⟩⟩

theorem silent {x : Row} (h : ¬rings x) (n : Nat) : ¬alarm.eventually (run x n) := by
  rw [Prefix.hears]
  rintro ⟨u,g⟩
  exact h ⟨n+u,by rw [run_add];exact g⟩

theorem unheard (m n : Nat) : ¬alarm.eventually (reached m n) :=
  silent (quiet m) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
