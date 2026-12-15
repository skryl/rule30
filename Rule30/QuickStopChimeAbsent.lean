import Rule30.QuickStopChimePort

/-! The same two addresses on the unmarked tape do not activate
the clock. Even forcing both high at the write date does nothing.
The surrounding orbit matters. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Port.Queue (Safe Stable quiet)

def absent (q : Digits) := restart (start false) 106 (pairMask true q)

variable (q : Digits)

set_option maxRecDepth 8000
set_option maxHeartbeats 15000000

theorem off :
    run (start false) 106 176=false ∧ run (start false) 106 172=true := by
  have h := (upper false).run 106 31
  have g := (upper false).run 106 27
  change run (start false) 106 176=_ at h
  change run (start false) 106 172=_ at g
  rw [h,g]
  decide +kernel

theorem absentPair : (absent q 106 176,absent q 106 172)=q := by
  rw [absent,offset _ (by decide),show 106-106=0 by decide,run,modify,modify,
    if_neg (by decide),if_neg (by decide),off.1,off.2]
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem insufficient (t : Nat) : absent q t 3=idle t := by
  have p := ((ready false).path (w:=27) (k:=10) (east _ _) (by decide) (by decide +kernel)).2.2
  have e : pairMask true q % 2^(20+11*10-106)=0 := by
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have g := transfer (ready false) (n:=35+11*30) (east _ _) p (by decide) e
  by_cases l : t<110
  · exact g.2.2 t l
  have h : Safe (after (load false) 106 (pairMask true q) (11*10)) 30 8 := by
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  have v := quiet g.1 g.2.1 h (t-110)
  rw [offset _ (by decide),←run_add,show 11*10-106+(t-110)=t-106 by omega,
    idle,show (t-110)%11=t%11 by omega] at v
  rw [absent,offset _ (by omega)]
  exact v

end Rule30.Quick.Stop.Free.Port.Chime
