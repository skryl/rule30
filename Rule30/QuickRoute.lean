import Rule30.QuickSelect

/-!
A single switch chooses both a logic operation and the physical location
of the recurring register. Only the chosen detector can ever report.
-/
namespace Rule30.Quick.Route

variable {x : Nat} {w a b : Bool}

theorem Prepared.reports (p : Prepared x w a b) (v : Bool) (t : Nat) :
    (port v).fires (run (Watched.state 0 x) t) ↔
      v=w ∧ ∃ n, t=44+8*n ∧ done (word (store x w) n) := by
  by_cases early : t<37
  · exact iff_of_false (p.quiet t early v) (by rintro ⟨_,n,e,_⟩;omega)
  have u := p.mount.reports p.ready v (t-37)
  rw [←run_add,show 37+(t-37)=t by omega] at u
  rw [u]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr (by omega) Iff.rfl

/-- Right-word storage is literal. In particular the same semantics
applies to all higher bits after the choice of controller. -/
theorem Prepared.archive (p : Prepared x w a b) (n i : Nat) :
    run (Watched.state 0 x) (37+8*n) (↑(spot w)+(1+↑i)) =
      (word (store x w) n).testBit i := by
  rw [run_add,p.mount.play,p.ready.round,row,right]

theorem Prepared.feedback (p : Prepared x w a b) (n : Nat) :
    let j : Int := spot w
    let y := run (Watched.state 0 x) (37+8*n)
    let z := run (Watched.state 0 x) (37+8*(n+1))
    z (j+1)=nand (y (j+1)) (!y (j+3) && !y (j+4) && y (j+5)) ∧
      z (j+2)=z (j+1) := by
  dsimp only
  rw [run_add,run_add _ 37, p.mount.play,p.mount.play,p.mount.play,p.mount.play,
    p.mount.play,p.mount.play]
  exact p.ready.cascade n

def memory (w a b : Bool) (u : Nat) := store (load w a b u) w

theorem reports (w a b : Bool) (u : Nat) (v : Bool) (t : Nat) :
    (port v).fires (run (initial w a b u) t) ↔
      v=w ∧ ∃ n, t=44+8*n ∧ done (word (memory w a b u) n) :=
  (prepared w a b u).reports _ _

theorem inactive (w a b : Bool) (u : Nat) :
    ¬(port (!w)).eventually (initial w a b u) := by
  rintro ⟨t,h⟩
  have p := ((reports w a b u _ t).mp h).1
  cases w <;> contradiction

theorem first (w a b : Bool) (u : Nat) (v : Bool) (t : Nat) (ht : t≤44) :
    (port v).fires (run (initial w a b u) t) ↔
      t=44 ∧ v=w ∧ logic w a b=true := by
  have p := prepared w a b u
  have e : done (word (memory w a b u) 0) ↔ logic w a b=true := by
    change (enable (store (load w a b u) w) && operand (store (load w a b u) w))=true ↔ _
    rw [p.enabled,p.input,Bool.true_and]
  rw [reports]
  constructor
  · rintro ⟨eq,n,time,d⟩
    rw [show n=0 by omega] at d
    exact ⟨by omega,eq,e.mp d⟩
  rintro ⟨time,eq,h⟩
  exact ⟨eq,0,by omega,e.mpr h⟩

theorem operated (w a b : Bool) (u : Nat) :
    let j : Int := spot w
    let y := run (initial w a b u) 37
    let z := run (initial w a b u) 45
    y (j+1)=true ∧ y (j+2)=true ∧ (!y (j+3) && !y (j+4) && y (j+5))=logic w a b ∧
      z (j+1)=(!logic w a b) ∧ z (j+2)=(!logic w a b) := by
  have p := prepared w a b u
  have q := p.feedback 0
  have e : run (initial w a b u) 37 (↑(spot w)+1)=true :=
    (p.mount 1).trans p.enabled
  have f : run (initial w a b u) 37 (↑(spot w)+2)=true :=
    (p.mount 2).trans (p.ready.1.trans p.enabled)
  have g : (!run (initial w a b u) 37 (↑(spot w)+3) &&
      !run (initial w a b u) 37 (↑(spot w)+4) &&
      run (initial w a b u) 37 (↑(spot w)+5))=logic w a b := by
    rw [initial,p.mount,p.mount,p.mount]
    exact p.input
  dsimp only
  refine ⟨e,f,g,?_⟩
  have h : run (initial w a b u) 45 (↑(spot w)+1)=
      nand (run (initial w a b u) 37 (↑(spot w)+1))
        (!run (initial w a b u) 37 (↑(spot w)+3) &&
         !run (initial w a b u) 37 (↑(spot w)+4) &&
         run (initial w a b u) 37 (↑(spot w)+5)) := q.1
  rw [e,g,nand,Bool.true_and] at h
  exact ⟨h,q.2.trans h⟩

theorem feedback (w a b : Bool) (u n : Nat) :
    let j : Int := spot w
    let y := run (initial w a b u) (37+8*n)
    let z := run (initial w a b u) (37+8*(n+1))
    z (j+1)=nand (y (j+1)) (!y (j+3) && !y (j+4) && y (j+5)) ∧
      z (j+2)=z (j+1) :=
  (prepared w a b u).feedback _

theorem simulation (w a b : Bool) (u : Nat) :
    (port w).eventually (initial w a b u) ↔ Halts next done (memory w a b u) := by
  have r : Ready (memory w a b u) := (prepared w a b u).ready
  rw [r.correct]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,n,_,d⟩ := (reports _ _ _ _ _ _).mp h
    exact ⟨8*n+7,(r.reports _).mpr ⟨n,rfl,d⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,d⟩ := (r.reports _).mp h
  exact ⟨44+8*n,(reports _ _ _ _ _ _).mpr ⟨rfl,n,rfl,d⟩⟩

end Rule30.Quick.Route
