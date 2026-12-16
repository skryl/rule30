import Rule30.CompassBellApertureSevenSoundPortRivetRailInstall

/-! A physical flip at a register or either instruction site
is tested at its actual time. For transferring the clock proof
one may replace the earlier rows by a fitted preimage. The
diagnostic itself uses the unmodified prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

variable {m : Int} {n k t : Nat} {x y : Row}

theorem preimage (x : Row) (k : Nat) (m : Int) :
    ∃z,run z k=Sentry.flip (run x k) m := by
  let y:=Sentry.flip (run x k) m
  refine ⟨Latch.fit x k m y,?_⟩
  funext i
  by_cases a : i≤m
  · exact (congrFun (Latch.fitted x k m y).1 i).trans (if_pos a)
  rw [(Latch.fitted x k m y).2 k (by omega) i (by omega)]
  conv => rhs;rw [Sentry.flip,Tower.trial,if_neg (by omega)]

theorem edited (h : Pin.Prepared x (k+t) n)
    (a : Pin.Ready (run (Sentry.flip (run x k) m) t) (Pin.base (k+t) n)) :
    Pin.Verdict (Pin.change x m k) (k+t) n
      (run (Sentry.flip (run x k) m) t (Pin.site (k+t) n)) := by
  obtain ⟨z,e⟩ := preimage x k m
  have g : Pin.Prepared z (k+t) n := by
    rw [Pin.Prepared,run_add,e];exact a
  have q := (Pin.splice h g (by omega) e).result
  rwa [run_add,e] at q

def change (p : Op) (j : Bool) : Op := if j then (p.1,!p.2) else (!p.1,p.2)
def control (m : Int) (j : Bool) := m-2+j.toNat

theorem changed (m : Int) (p : Op) (j : Bool) (i : Int) (l : m-14≤i) (r : i<m) :
    top m (change p j) i=if i=control m j then !top m p i else top m p i := by
  have q : ∀a b j : Bool,∀k : Fin 14,
      (plate (change (a,b) j)).testBit k.val=
       if k.val=12+j.toNat then !(plate (a,b)).testBit k.val
       else (plate (a,b)).testBit k.val := by decide +kernel
  simp only [top,show i=control m j ↔ (i-(m-14)).toNat=12+j.toNat by unfold control;omega]
  exact q p.1 p.2 j ⟨(i-(m-14)).toNat,by omega⟩

theorem flipControl (m : Int) (p : Op) (ps : Program) (j : Bool) (y x : Row) :
    Sentry.flip (board (p::ps) m y x) (control m j)=board (change p j::ps) m y x := by
  have h : m-14≤control m j ∧ control m j<m := by unfold control;cases j <;> simp <;> omega
  funext i
  simp only [Sentry.flip,Tower.trial,board,panel,link,join]
  by_cases l : m-14≤i
  · by_cases r : i<m
    · simp only [if_pos r]
      simp only [if_neg (show ¬i<m-14 by omega),if_pos h.2,if_neg (show ¬control m j<m-14 by omega),
        changed m p j i l r]
      by_cases v : i=control m j <;> simp [v]
    rw [if_neg r,if_neg r,if_neg (show i≠control m j by omega)]
  simp only [if_neg (show i≠control m j by omega),if_pos (by omega : i<m),
    if_pos (by omega : i<m-14)]

theorem flipRegister (ps : Program) (m : Int) (y x : Row) :
    Sentry.flip (board ps m y x) m=board ps m y (Sentry.flip x m) := by
  funext i
  simp only [board,join,Sentry.flip,Tower.trial,if_neg (show ¬m<m by omega)]
  by_cases l : i<m
  · rw [if_neg (by omega),if_pos l,if_pos l]
  rw [if_neg l,if_neg l]

theorem reuse (ps qs : Program) (p : Op) (n : Nat) (x : Row) (j : Bool) :
    let m:=location (ps++p::qs).length n ps.length
    Sentry.flip (run (install n (ps++p::qs) x) (ticks ps)) (control m j)=
      run (install n (ps++change p j::qs) x) (ticks ps) := by
  simp only [install,advance,station,location,List.length_append,List.length_cons,flipControl]

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
