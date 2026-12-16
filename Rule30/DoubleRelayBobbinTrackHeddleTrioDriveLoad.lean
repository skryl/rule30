import Rule30.DoubleRelayBobbinTrackHeddleTrioDriveRead
import Rule30.DoubleRelayBobbinTrackHeddlePriorityResult

/-! Four independently encoded rule bits at fixed offsets of a 696-command cyclic tag table. The layout does not depend on which command, if any, first sets the permanent state. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Drive
open Priority (Data turn Fire Live mode)
variable (east : Row) (v : Data)

/-- A single raw input cell encodes one table digit, active low. -/
def active (n : Nat) := ∃j : Fin 4,n=turn j ∧ v j=false
instance (n : Nat) : Decidable (active v n) := by
  apply decidable_of_iff (¬ ∀ j : Fin 4, ¬(n=turn j ∧ v j=false))
  unfold active
  exact Classical.not_forall_not
def deck : Deck := ⟨232,by decide,fun k => decide (active v k.val)⟩

private theorem range (j : Fin 4) : turn j<232 :=
  (show ∀i : Fin 4,turn i<232 by decide) j

theorem tableBit (n : Nat) :
    (deck v).command n=true ↔ active v (n%232) := decide_eq_true_iff

theorem slot (j : Fin 4) : (deck v).command (turn j)=(!v j) := by
  apply Bool.eq_iff_iff.mpr
  rw [tableBit,Nat.mod_eq_of_lt (range j),Bool.not_eq_true']
  constructor
  · rintro ⟨i,e,l⟩
    have g := (show ∀i j : Fin 4,turn i=turn j → i=j by decide) j i e
    rw [g];exact l
  exact fun l => ⟨j,rfl,l⟩

private theorem next (n : Nat) :
    Fire v (n+1) ↔ Fire v n ∨ (deck v).command n=true := by
  rw [tableBit]
  constructor
  · rintro ⟨j,d,f,l⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|g
    · right;rw [←e,Nat.mod_eq_of_lt (range j)];exact ⟨j,rfl,f⟩
    exact Or.inl ⟨j,d,f,g⟩
  rintro (⟨j,d,f,l⟩|⟨j,e,f⟩)
  · exact ⟨j,d,f,by omega⟩
  have u := Nat.mod_le n 232
  have m := (show ∀i k : Fin 4,i.val<k.val → turn i<turn k by decide)
  rcases Priority.select v with g|⟨k,d,r⟩
  · rw [g] at f;contradiction
  refine ⟨k,d,r,?_⟩
  by_cases h : j.val<k.val
  · exact Bool.noConfusion (f.symm.trans (d j h))
  by_cases q : j=k
  · rw [q] at e;omega
  have := m k j (by omega)
  omega

theorem step (n : Nat) :
    beginBit (Priority.board east v) (n+1)=(beginBit (Priority.board east v) n || (deck v).command n) := by
  apply Bool.eq_iff_iff.mpr
  rw [beginBit,beginBit,Bool.or_eq_true,Priority.output,Priority.output,next]

theorem runAll : Runs (deck v) (Priority.board east v) := by
  have r := Priority.ready east v
  refine ⟨r,fun n => ?_⟩
  have z : run (run (Priority.board east v) (11*n)) 11 2=(Settle.reg (mode v n)).testBit 11 := by
    rw [←run_add,show 11*n+11=11*(n+1) by omega]
    apply Bool.eq_iff_iff.mpr
    rw [Priority.output,mode]
    by_cases h : Fire v n
    · have g := (next v n).mpr (Or.inl h)
      rw [if_pos h]
      exact iff_of_true g rfl
    rw [if_neg h]
    by_cases g : Fire v (n+1)
    · rw [if_pos g];exact iff_of_true g rfl
    rw [if_neg g];exact iff_of_false g (by decide)
  apply wires (r.returning n) _ (mode v n) _ z
  · rw [←z,←run_add,show 11*n+11=11*(n+1) by omega]
    exact step east v n
  intro t l
  rw [←run_add]
  exact Priority.partialTrace east v n t l

theorem switch (j : Fin 4) (h : Live v j) :
    liveBit (Priority.board east v) (turn j)=(!v j) := by
  have a := (Priority.contact east v j h).1
  rw [liveBit,run_add,((runAll east v).pins (turn j)).write a,slot]

end Drive

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
