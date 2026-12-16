import Rule30.DoubleTapePentRadixTripleStreamCompare

/-! The AND gate realizes every positive first alarm turn. Each
ordinary run receives periodic raw data and no timed intervention.
The corresponding CTS appendants have lengths 0, 1, 2 and 3. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Release
open Tag (Alarm Quiet)

def final (n : Nat) : Data := (decide (n%3=1),decide (n%3=2))
def timed (n : Nat) : Schedule :=
  ⟨8,fun m => if m%(n/3+1)=n/3 then final n else (true,true)⟩

theorem letters (p : Schedule) (h : p.table=8) (m : Nat) :
    p.letter m=match p.data m with
    | (false,false) => []
    | (true,false) => [true]
    | (false,true) => [false,true]
    | (true,true) => [true,true,true] := by
  unfold Schedule.letter Schedule.test Schedule.u Schedule.v
  rw [h]
  obtain ⟨a,b⟩ := p.data m
  cases a <;> cases b <;> rfl

theorem periodic (n : Nat) : (timed n).Repeats (n/3+1) := by
  refine ⟨by omega,fun i => ?_⟩
  simp only [timed,Nat.add_mod_right]

theorem endAt (n : Nat) : (timed n).data (n/3)=final n := by
  simp [timed,Nat.mod_eq_of_lt (show n/3<n/3+1 by omega)]

theorem failure (n : Nat) : (timed n).failure (n/3) := by
  constructor
  · rw [Schedule.test,Schedule.u,Schedule.v,endAt]
    change eval 8 (final n).1 (final n).2=false
    unfold final
    have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide
  intro i l
  have a : (timed n).data i=(true,true) := by
    simp only [timed,Nat.mod_eq_of_lt (show i<n/3+1 by omega),if_neg (show i≠n/3 by omega)]
  rw [Schedule.test,Schedule.u,Schedule.v,a]
  exact (by decide : eval 8 true true=true)

theorem due (n : Nat) : (timed n).due (n/3)=n+1 := by
  rw [Schedule.due,Schedule.wait,Schedule.u,Schedule.v,endAt]
  simp only [final,decide_eq_true_eq]
  split <;> first | omega | split <;> omega

theorem arbitrary (n : Nat) :
    ∃e : Encoding,let x := e.row [true]
      Installed x (timed n) ∧ Alarm x (anchor (n+1)) ∧
      (simulation (periodic n)).Rel (CTS.initial _ [true]) x := by
  obtain ⟨e,s⟩ := installation (periodic n)
  have h := s.first (failure n)
  rw [due] at h
  exact ⟨e,s,h,⟨_,0,s,rfl,rfl⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Release
