import Rule30.PentaTollEastStrikeGridFiltered

/-! A gate cannot affect its own eastern pickups. Changing the current
or later commands, even on a different periodic program, cannot make
an unrelated input disappear. This gives a conditional obstruction to
replacing only the truth table at the first enabled slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Filter
open Routing.Op (Pins)
open StrikePort (digit)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

variable {p q : Program} {k t : Nat} {i : Int}

/-- k complete slots and the Duet portion of the following slot agree. -/
theorem prefixPins (p q : Program) (n k : Nat)
    (prior : ∀j,j<k → p (n+j)=q (n+j)) :
    Pins (supply p n) (524288*k+69537) (supply q n) := by
  induction k generalizing n with
  | zero =>
    have h : Pins (path (p n) (finish (supply p (n+1)))) 0
        (path (q n) (finish (supply q (n+1)))) := by
      intro j l u;omega
    intro j l u
    rw [assembled p n j u,assembled q n j u]
    exact Duet.supplyPins Quartet.reset h j (by omega) u
  | succ k ih =>
    have e : p n=q n := by simpa using prior 0 (by omega)
    have h := ih (n+1) (by
      intro j l
      rw [show n+1+j=n+(j+1) by omega]
      exact prior _ (by omega))
    intro j l u
    rw [assembled p n j u,assembled q n j u,←e]
    exact loadPins (p n) h j (by omega) u

theorem cone (prior : ∀j,j<k → p j=q j) (u : List Bool)
    (l : -(524288*(k:Int)+69537)≤i-t) :
    run (row p u) t i=run (row q u) t i := by
  apply light_cone
  intro j a _
  by_cases h : j<0
  · rw [row_eq,row_eq,if_pos h,if_pos h]
    exact prefixPins p q 0 k (by simpa using prior) j (by omega) h
  rw [row_eq,row_eq,if_neg h,if_neg h]

def input (x : Row) (k : Nat) :=
  digit (run x (524288*k+69108) 168) (run x (524288*k+69116) 165)

theorem sameInput (prior : ∀j,j<k → p j=q j) (u : List Bool) :
    input (row p u) k=input (row q u) k := by
  rw [input,input,cone (t:=524288*k+69108) (i:=168) prior u (by omega),
    cone (t:=524288*k+69116) (i:=165) prior u (by omega)]

/-- Compare the actual output of q against the pickups of p. -/
theorem retable (prior : ∀j,j<k → p j=q j) (u : List Bool) :
    single (row q u) (524288*k+70515) ↔ accepts (q k) (input (row p u) k)=true := by
  rw [sameInput prior u]
  have h := Window.atOffset (profile (seed q u)) k (by decide : 70515<524288)
  exact ⟨fun z => (h.1 z).2,fun z => confirmsPair (h.2 ⟨rfl,z⟩)⟩

def schedule (m : Mask) : Program := fun j => if j%14=5 then m else 0

theorem repeats (m : Mask) : Repeats (schedule m) 0 14 := by
  refine ⟨by decide,fun j _ => ?_⟩
  simp [schedule,show (j+14)%14=j%14 by omega]

def receiver (m : Mask) := install (schedule m) 0 14

theorem silent (u : List Bool) (t : Nat) : ¬single ((receiver 0).row u) t := by
  rw [receiver,built (repeats 0)]
  intro z
  obtain ⟨j,_,h⟩ := Window.locate (profile (seed (schedule 0) u)) z
  have off : ∀d : StrikePort.Digit,accepts 0 d=false := by decide +kernel
  simp [event,schedule,off] at h

theorem choice (u : List Bool) (m : Mask) :
    single ((receiver m).row u) (524288*5+70515) ↔
      accepts m (input (lyric.row u) 5)=true := by
  have prior : ∀j,j<5 → policy j=schedule m j := by
    intro j l
    simp [policy,schedule,show j%14≠5 by omega]
  rw [receiver,built (repeats m),lyric,built periodic]
  exact retable prior u

/-- If negative inputs exhaust all four possibilities at slot 5, every
nonzero mask accepts some negative there. The zero mask also loses
every positive at every later slot. This says nothing about changing
the earlier commands, the eastern encoder, or the observation itself. -/
theorem obstruction (bad : List Bool → Prop)
    (cover : ∀d : StrikePort.Digit,∃u,bad u ∧ input (lyric.row u) 5=d) (m : Mask) :
    (∀u t,¬single ((receiver m).row u) t) ∨
    ∃u,bad u ∧ single ((receiver m).row u) (524288*5+70515) := by
  by_cases h : m=0
  · subst m;exact .inl silent
  have nonempty : ∀s : Mask,s≠0 → accepts s 0=true ∨ accepts s 1=true ∨
      accepts s 2=true ∨ accepts s 3=true := by decide +kernel
  have hit : ∃d : StrikePort.Digit, accepts m d=true := by
    rcases nonempty m h with w|w|w|w
    · exact ⟨0,w⟩
    · exact ⟨1,w⟩
    · exact ⟨2,w⟩
    exact ⟨3,w⟩
  obtain ⟨d,v⟩ := hit
  obtain ⟨u,b,w⟩ := cover d
  refine .inr ⟨u,b,(choice u m).mpr ?_⟩
  rw [w,v]

end Rule30.Penta.Toll.East.StrikeGrid.Filter
