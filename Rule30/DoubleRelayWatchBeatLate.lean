import Rule30.DoubleRelayWatchBeat

/-! The same eleven-tick check works from any suffix with a compatible
key, including on the suffix following a diagnostic write. -/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Column
set_option Elab.async false

structure Rhythm (x : Row) (b : Bool) (offset tick : Nat) : Prop where
  long : 11≤tick
  prior : ∀ t<tick, run x t 2=Heartbeat.high 0 (offset+t)
  active : b=true → Heartbeat.high 0 (offset+tick)=true ∧ run x tick 2=false
  quiet : b=false → ∀ t, run x t 2=Heartbeat.high 0 (offset+t)

variable {x : Row} {b : Bool} {p d t u : Nat}

theorem Rhythm.first (r : Rhythm x b p d) (s : Nat) :
    Heartbeat.breaks x s ↔ b=true ∧ s=d := by
  have g (i : Nat) (a : 11≤i) (l : i<d) : run x i 2=run x (i-11) 2 := by
    rw [r.prior _ l,r.prior _ (by omega),Heartbeat.prior _ (by omega),
      Nat.add_sub_assoc a]
  have h (ok : b=true) : Heartbeat.lost x d := by
    obtain ⟨e,f⟩ := r.active ok
    have v := r.long
    refine ⟨v,?_,f⟩
    rw [r.prior _ (by omega),←Nat.add_sub_assoc v,←Heartbeat.prior _ (by omega),e]
  constructor
  · intro z
    have a := z.1.1
    have c : b=true := by
      by_cases e : b=true
      · exact e
      have m := r.quiet (Bool.eq_false_iff.mpr e)
      exfalso
      apply Heartbeat.incompatible z.1
      rw [m,m,Heartbeat.prior _ (by omega),Nat.add_sub_assoc a]
    refine ⟨c,?_⟩
    rcases Nat.lt_trichotomy s d with l|l|l
    · exact False.elim (Heartbeat.incompatible z.1 (g s a l))
    · exact l
    exact False.elim (Heartbeat.incompatible (h c) (z.2 _ r.long l))
  rintro ⟨c,rfl⟩
  exact ⟨h c,g⟩

theorem Rhythm.after (r : Rhythm x b p d) (h : u+11≤d) :
    Rhythm (run x u) b (p+u) (d-u) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro i l
    rw [←run_add,Nat.add_assoc]
    exact r.prior _ (by omega)
  · intro e
    rw [←run_add,Nat.add_assoc,Nat.add_sub_of_le (by omega : u≤d)]
    exact r.active e
  intro e i
  rw [←run_add,Nat.add_assoc,r.quiet e]

theorem beat (h : Key.Open (run x t) (index t) true) :
    Rhythm x (run x t (pin t)) 0 (date t+1) := by
  have a := armed h
  have r := result h
  have lo : 11≤date t+1 := by unfold date lag;omega
  by_cases e : run x t (pin t)=true
  · have w := (Heartbeat.pair_time a).mpr (r.sound e).1
    obtain ⟨_,p,g,z⟩ := Heartbeat.clock a ((Heartbeat.first_miss a).mp w)
    exact ⟨lo,fun i l => by rw [Nat.zero_add];exact p i l,
      fun _ => by rw [Nat.zero_add];exact ⟨g,z⟩,fun f => False.elim (by simp [e] at f)⟩
  have m := Heartbeat.forever a (fun u => e (r.hears.mp ((Column.equivalence a).mpr u)))
  exact ⟨lo,fun i _ => by rw [Nat.zero_add];exact m i,fun f => False.elim (e f),
    fun _ i => by rw [Nat.zero_add];exact m i⟩

theorem beatLate (b : Blank x) (l : u≤t) (h : Key.Open (run x u) (index t) true) :
    Rhythm x (run x u (pin t)) (t-u) (u+lag t+1) := by
  obtain ⟨j,p⟩ := b
  let z := Back.prepare x j (t-u)
  have a : run z (t-u)=x := (Back.earlier p _).1
  have e : run z t=run x u := by
    conv => lhs;rw [←Nat.sub_add_cancel l,run_add,a]
  have r : Key.Open (run z t) (index t) true := e.symm ▸ h
  have g := (beat r).after (u:=t-u) (by unfold date lag;omega)
  rwa [a,e,Nat.zero_add,show date t+1-(t-u)=u+lag t+1 by unfold date;omega] at g

end Rule30.Two.Feedback.Five.Watch.Window
