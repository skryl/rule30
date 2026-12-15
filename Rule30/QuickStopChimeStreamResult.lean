import Rule30.QuickStopChimeStreamClock

/-! Arbitrarily many ordinary 100 writes leave the oscillator
unchanged. A phase-one writer is necessary and sufficient on
these inputs. With any nonempty payload the break precedes
completion, ruling out causation by the completed pair there. -/
namespace Rule30.Quick.Stop.Free.Port.Chime.Stream
open Rotor.Front.Pair.Compass.Queue
open Port.Queue (Denied Safe Stable quiet)
open Ruler (frame)

variable (s : Tape)

theorem negative (h : s.b=false) : Stable (start s) := by
  have g := east s (n:=35+11*40) (by decide)
  rw [h] at g
  exact quiet (ready s) g idleStart

set_option maxRecDepth 6500
set_option maxHeartbeats 10000000

private theorem check :
    clear (load true) 60=true ∧ sample (Port.raw (load true) 60)=39 := by decide +kernel

theorem positive (h : s.b=true) :
    First (issued (start s)) 60 ∧ arrival (start s) 60=692 ∧
    operand (run (start s) 660)=39 := by
  have v := east s (n:=27+11*60) (by decide)
  rw [h] at v
  have a := ready s
  have g := (a.prefix (w:=27) v (by decide) check.1 (Nat.le_refl _)).trans check.2
  refine ⟨a.positive (w:=27) v (by decide) check.1 (by rw [check.2];decide),?_,g⟩
  rw [arrival,choice,delay,g];decide

theorem exact (t : Nat) :
    reports (start s) t ↔ s.b=true ∧ t=692 := by
  cases h : s.b
  · refine iff_of_false ?_ (fun v => Bool.false_ne_true v.1)
    intro g
    have a := (ready s).armed
    have v := a.exact_stop.2.2.1.mp ⟨_,g⟩
    have y := negative s h
    exact a.exact_stop.1.mpr v ⟨0,fun i _ => by rw [y,y,period]⟩
  have g := positive s h
  rw [((ready s).break_at g.1).2.1,g.2.1,iff_true_intro rfl,true_and]

theorem warning (t : Nat) :
    Look.flag (start s) t ↔ s.b=true ∧ t=649 := by
  rw [Look.alarm (ready s),exact]
  exact ⟨fun g => ⟨g.2.1,by omega⟩,fun g => ⟨by omega,g.1,by omega⟩⟩

theorem cue (h : s.b=true) :
    Look.flag (start s) 649 ∧ Look.sign (run (start s) 649)=true ∧
    run (start s) 649 25=false ∧
    ∀ r : Fin 8,run (Look.put (run (start s) 649) r) 43 3=decide (r.val=4) := by
  have g := (warning s 649).mpr ⟨h,rfl⟩
  refine ⟨g,g.2,?_,Look.truth (ready s) g⟩
  have a := (Look.states (ready s) g).2.2.1
  rw [show 649+11=660 from rfl,(positive s h).2.2] at a
  have e : ∀ b : Bool,39=(if b then 125 else 39) → b=false := by decide
  exact e _ a

theorem loss (h : s.b=true) : (∀ t<692,run (start s) t 3=idle t) ∧
    (∀ t,692≤t → ∃ d,d<34 ∧ run (start s) (t+d) 3≠run (start s) (t+d+11) 3) := by
  have g := positive s h
  rw [←g.2.1]
  have y := (ready s).break_at g.1
  exact ⟨y.1,y.2.2⟩

theorem writerVeto (h : s.b=true) : Denied (start s) 6 76 := by
  have g := east s (n:=35+11*62+11*1) (by decide)
  rw [h] at g
  refine Port.Queue.denied (n:=62) (k:=1) (r:=8) (ready s) g
    (fun j l => (positive s h).1.2 j (by omega)) (by decide) (by decide) ?_
  decide +kernel

theorem link :
    let y := start s
    let m := ∃ i,Binary.Report (clock s) [0,2,3] 1 i 0
    (m ↔ ∃ i,marker (current s i).tape) ∧
    (m ↔ ∃ t,Look.flag y t) ∧ (m ↔ ∃ t,reports y t) ∧
    (m ↔ ¬recovers y) := by
  dsimp only
  rw [(first s).2.2,(reserved s).2.2.2]
  refine ⟨Iff.rfl,⟨fun h => ⟨_,(warning s _).mpr ⟨h,rfl⟩⟩,?_⟩,
    ⟨fun h => ⟨_,(exact s _).mpr ⟨h,rfl⟩⟩,?_⟩,?_,?_⟩
  · rintro ⟨t,g⟩
    exact ((warning s t).mp g).1
  · rintro ⟨t,g⟩
    exact ((exact s t).mp g).1
  · exact fun h => (ready s).exact.1.mpr ⟨60,(positive s h).1.1⟩
  intro g
  cases h : s.b
  · have y := negative s h
    exact False.elim (g ⟨0,fun i _ => by rw [y,y,period]⟩)
  rfl

theorem writes (h : busy s) (n : Nat) :
    ∃ i,n<i ∧ n<time s i ∧ ∃ w,
      (current s i).phase.val=2 ∧ (current s i).tape=true::w ∧
      (current s (i+1)).tape=w++[true,false,false] ∧
      Binary.parse (clock s) 5 (frame (start s) (time s i)) i (true::w)=true ∧
      (∀ d,Binary.Move (clock s) [0,2,3] (frame (start s) (time s i)) d ↔
        time s (i+1)=time s i+2*d) ∧
      ¬marker (current s (i+1)).tape ∧ ¬Look.flag (start s) (time s i) ∧
      run (start s) (time s i) 3=idle (time s i) := by
  have live (j : Nat) : Flare.Focus.Path.live program (tape s) j := fun i _ => running s h i
  have b (i : Nat) : i≤time s i := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (commands s (live (i+1))).2.2
  obtain ⟨i,a,w,p,v,t⟩ := more s h (n+1)
  obtain ⟨u,r,_⟩ := commands s (live (i+1))
  rw [v] at u
  exact ⟨i,a,Nat.lt_of_lt_of_le a (b i),w,p,v,t,u,r,(silent s h.1 _).2,
    fun g => Bool.false_ne_true (h.1.symm.trans ((warning s _).mp g).1),negative s h.1 _⟩

theorem later (h : s.b=true) (e : s.u≠[]) :
    reports (start s) 692 ∧ 692<time s 2 ∧
    marker (current s 2).tape := by
  have u := (timing s h).2 e
  exact ⟨(exact s _).mpr ⟨h,rfl⟩,by omega,(reserved s).2.2.1.mpr h⟩

end Rule30.Quick.Stop.Free.Port.Chime.Stream
