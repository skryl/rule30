import Rule30.PentaTollSwiftWakeSwitchCells

/-!
The physical alarm is the same pattern at the same fixed sites on
every input. The loading and addition packets never announce it.
After the final sum, that bit is an operand at every later turn.
If high it enables a report every second turn, otherwise no report
ever occurs. The first eligible date grows with the input width.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {x : Row} {c : Bool} {w : List Bool}

def date (w : List Bool) := time w.length+150309

theorem quiet (c : Bool) (w : List Bool) (k : Nat) (l : k<finish w) :
    state c w k≠2 := by
  rw [state,if_pos l]
  dsimp only
  split
  · exact (show ∀ q : Bool,latch q≠2 by decide +kernel) _
  split
  · exact (show ∀ q b : Bool,add q b≠2 by decide +kernel) _ _
  exact (show ∀ q b : Bool,take q b≠2 by decide +kernel) _ _

theorem reports (c : Bool) (w : List Bool) (k : Nat) :
    state c w k=2 ↔ finish w≤k ∧ (k-finish w)%2=0 ∧ high c w=true := by
  by_cases l : k<finish w
  · exact iff_of_false (quiet c w _ l) (fun g => by omega)
  rw [active c w k (by omega)]
  have test : ∀ q b : Bool,Key.burst.addr (q,b)=2 ↔ q=false ∧ b=true := by decide +kernel
  rw [test,phase,decide_eq_false_iff_not]
  exact ⟨fun ⟨g,z⟩ => ⟨by omega,by omega,z⟩,fun ⟨_,g,z⟩ => ⟨by omega,z⟩⟩

theorem schedule (h : Ready x c w) (t : Nat) :
    Toll.plate.fires (run x t) ↔ high c w=true ∧ ∃ m,t=date w+139074*m := by
  rw [Toll.Ready.spatial h (runs c w)]
  simp only [reports,Toll.anchor,Rule30.HiddenTile.Holly.Home.period,date,time,finish]
  constructor
  · rintro ⟨k,e,l,q,g⟩
    exact ⟨g,(k+1-3*(w.length+1))/2,by omega⟩
  rintro ⟨g,m,e⟩
  exact ⟨3*w.length+2+2*m,by omega,by omega,by omega,g⟩

theorem sameAlarm (h : Ready x c w) (t : Nat) :
    Toll.sparse (run x) t ↔ Toll.plate.fires (run x t) :=
  ((Toll.Ready.screen h (runs c w)).taps t).trans (Toll.Ready.spatial h (runs c w) t).symm

theorem generated (h : Ready x c w) :
    stream x w.length=high c w :=
  (emits h w.length (by omega)).2.1.trans (last c w)

theorem alarm (h : Ready x c w) (t : Nat) :
    Toll.plate.fires (run x t) ↔
      run x (time w.length+69539) 5=true ∧ ∃ m,t=date w+139074*m := by
  rw [schedule h,←generated h,stream]

theorem first (h : Ready x c w) :
    (Toll.plate.fires (run x (date w)) ↔ high c w=true) ∧
    ∀ t,t<date w → ¬Toll.plate.fires (run x t) := by
  rw [schedule h]
  refine ⟨⟨fun a => a.1,fun g => ⟨g,0,by omega⟩⟩,?_⟩
  intro t l a
  obtain ⟨_,m,e⟩ := (schedule h t).mp a
  omega

theorem ever (h : Ready x c w) :
    (∃ t,Toll.plate.fires (run x t)) ↔ high c w=true :=
  ⟨fun ⟨t,e⟩ => ((schedule h t).mp e).1,fun g => ⟨date w,(first h).1.mpr g⟩⟩

theorem late (h : Ready x c w) (L : Nat) :
    (∃ t,L≤t ∧ Toll.plate.fires (run x t)) ↔ high c w=true := by
  refine ⟨fun ⟨t,_,e⟩ => ((schedule h t).mp e).1,fun a => ?_⟩
  exact ⟨date w+139074*L,by omega,(schedule h _).mpr ⟨a,L,rfl⟩⟩

/-- Once the high sum has arrived, it keeps enabling or inhibiting
the stationary gates themselves. The other operand toggles forever. -/
theorem reuse (h : Ready x c w) (m : Nat) :
    let t := time (w.length+1)+69537*m
    let q := run x t 5
    let b := stream x w.length
    q=decide (m%2=1) ∧ run x t 4=b ∧ run x (t+1) 5=(!(q && b)) ∧
    run x (t+2) 5=(q ^^ b) ∧ run x (t+69537) 5=(!q) := by
  let k := finish w+m
  let t := time (w.length+1)+69537*m
  have e : 69537*k=t := by unfold k finish t time;omega
  have a := turn h k
  have v := turn h (k+1)
  rw [active _ _ _ (by unfold k;omega),e] at a
  rw [active _ _ _ (by unfold k;omega),toggle _ _ (by unfold k;omega),Nat.mul_succ,e] at v
  obtain ⟨q,b,g,u,_⟩ := burstCells a
  have f := (burstCells v).1
  dsimp only
  rw [run_add x t 1,run_add x t 2,q,generated h]
  refine ⟨?_,b,g,u,f⟩
  rw [phase,show k-finish w=m by unfold k;omega]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
