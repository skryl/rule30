import Rule30.PentaTollSwiftWakeDrive

/-!
The generated high sum enters both the enable and the switch site.
A spatial pattern tested identically at all dates reports exactly
when this sum is high. A one-site diagnostic after the handoff then
delays the first report by 139074 ticks and exchanges all phases.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Drive
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 1650

variable {x : Row} {c : Bool} {w : List Bool}

theorem initialStock (w : List Bool) :
    Routing.Op.Pins (Toll.supply (program w) 0) (69537*head w)
      (Toll.supply (Switch.program w) 0) := by
  have u (n k : Nat) (l : k+n≤head w) :
      Toll.build (program w) k n=Toll.build (Switch.program w) k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [Toll.build,Toll.build,program,if_pos (by omega),ih (k+1) (by omega)]
  intro i l v
  rw [Toll.pins (program w) 0 (head w) i l v,Toll.pins (Switch.program w) 0 (head w) i l v,
    u _ _ (by omega)]

theorem agrees (c : Bool) (w : List Bool) (t : Nat) (i : Int)
    (l : -↑(69537*head w:Nat)≤i-t) :
    run (row c w) t i=run (Switch.row c w) t i := by
  apply light_cone
  intro j a _
  rw [row,Switch.row,Toll.row,Toll.row]
  split
  · exact initialStock w _ (by omega) (by omega)
  rfl

theorem stream (c : Bool) (w : List Bool) (j : Nat) (l : j≤w.length) :
    Switch.stream (row c w) j=Switch.sum c w j := by
  rw [Switch.stream,agrees _ _ _ _ (by unfold Switch.time head;omega)]
  exact (Switch.emits (Switch.seeded c w) _ l).2.1

private theorem eq_of_all (f g : Nat → Bool) (n : Nat)
    (a : ∀ j,j<n → f j=g j) : Line.number f n=Line.number g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Line.number,Line.number,ih (fun j l => a j (by omega)),a n (by omega)]

theorem arithmetic (c : Bool) (w : List Bool) :
    Line.number (Switch.stream (row c w)) (w.length+1)=
      Line.number (Line.bit w) w.length+c.toNat := by
  refine Eq.trans (eq_of_all _ _ _ ?_) (Switch.totals (Switch.seeded c w))
  intro i l
  exact (stream c w i (by omega)).trans (Switch.emits (Switch.seeded c w) i (by omega)).2.1.symm

theorem attached (c : Bool) (w : List Bool) :
    let x := row c w
    let b := Switch.stream x w.length
    run x (delay w) 7=b ∧ run x (delay w) 4=b ∧ Latch.Ready (run x (delay w)) true b := by
  dsimp only
  rw [stream _ _ _ (by omega),Switch.last]
  have v := received (seeded c w)
  have e := v
  rw [Latch.Ready,Latch.initial] at e
  have bits (a : Bool) :
      (Five.packet (Latch.enter true a)).testBit 7=a ∧
      (Five.packet (Latch.enter true a)).testBit 4=a := by
    cases a <;> decide +kernel
  exact ⟨(e.data 7 (by decide)).symm.trans (bits _).1,
    (e.data 4 (by decide)).symm.trans (bits _).2,v⟩

theorem quiet (h : Ready x c w) (t : Nat) (l : t<delay w) :
    ¬Toll.plate.fires (run x t) := by
  rw [Toll.Ready.spatial h (runs c w)]
  rintro ⟨k,e,p⟩
  have a : k<Switch.finish w := by
    rw [←date] at l
    unfold Toll.anchor Rule30.HiddenTile.Holly.Home.period at e
    omega
  by_cases u : k+1<Switch.finish w
  · rw [state,if_pos u] at p
    exact Switch.quiet _ _ _ u p
  have g := tail c w 0
  rw [Nat.add_zero,Latch.initial] at g
  rw [show k+1=Switch.finish w by omega,g] at p
  exact (show ∀ b : Bool,Latch.enter true b≠2 by decide +kernel) _ p

theorem schedule (h : Ready x c w) (t : Nat) :
    Toll.plate.fires (run x t) ↔ Switch.high c w=true ∧
      ∃ m,t=delay w+11235+278148*m := by
  by_cases l : t<delay w
  · refine iff_of_false (quiet h t l) ?_
    rintro ⟨_,m,e⟩
    omega
  obtain ⟨u,rfl⟩ : ∃ u,t=delay w+u := ⟨t-delay w,by omega⟩
  rw [run_add,Latch.alarm (received h)]
  have p (m : Nat) : Latch.phase true m=true ↔ m%2=0 := by
    by_cases g : m%2=1
    · simp [Latch.phase,g]
    simp [Latch.phase,g,show m%2=0 by omega]
  simp only [p,Latch.time]
  constructor
  · rintro ⟨b,m,e,f⟩
    exact ⟨b,m/2,by omega⟩
  rintro ⟨b,m,e⟩
  exact ⟨b,2*m,by omega,by omega⟩

theorem trigger (c : Bool) (w : List Bool) (t : Nat) :
    let x := (machine w).row [c]
    Toll.plate.fires (run x t) ↔ run x (Switch.time w.length+69539) 5=true ∧
      ∃ m,t=delay w+11235+278148*m := by
  rw [installed]
  dsimp only
  rw [schedule (seeded _ _),←Switch.last,←stream c w _ (by omega)]
  rfl

theorem delayed (h : Ready x c w) (e : Switch.high c w=true) (t : Nat) :
    Toll.plate.fires (run (Switch.flip7 (run x (delay w))) t) ↔
      ∃ m,t=150309+278148*m := by
  have v := received h
  rw [e] at v
  rw [Latch.alarm (Latch.alternate v)]
  have p (m : Nat) : Latch.phase (!true) m=true ↔ m%2=1 := by simp [Latch.phase]
  simp only [p,Latch.time]
  constructor
  · rintro ⟨_,m,g,u⟩
    exact ⟨m/2,by omega⟩
  rintro ⟨m,g⟩
  exact ⟨True.intro,2*m+1,by omega,by omega⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Drive
