import Rule30.PentaTollSwiftBootSoloBounceGap
import Rule30.PentaTollSwiftBootSoloRecurrence

/-! If the ordered prefixes hold for every horizon, arbitrarily
late short gaps identify the reversals. The actual site-3 column
cannot then be eventually periodic. The unbounded premise concerns
only this particular six-instruction loop. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

variable {x : Trace} {b : Nat}

theorem Infinite.size (h : Live x) (v : Infinite x b) (n : Nat) :
    (pending x 0 (Transfer.word 0 b) (date b n)).length=b+n+4 := by
  rw [(atDate h (initial _) (v (date b n))).2,Transfer.size]
  unfold Transfer.width
  omega

theorem Infinite.reports (h : Live x) (v : Infinite x b) (n : Nat) :
    report x (date b n) (gap (b+n)) := by
  have r := cadence h (initial _) (v (date b (n+1)))
  rw [Nat.zero_add] at r
  exact r

theorem Infinite.aperiodic (h : Live x) (v : Infinite x b) :
    ¬Transfer.Periodic (alarm x) := by
  rintro ⟨m,p,l,g⟩
  have r := v.reports h (m+p)
  have u : p<gap (b+(m+p)) := by have := large (b+(m+p));omega
  have f := g (date b (m+p)) (by have := after b (m+p);omega)
  exact Bool.false_ne_true ((r.2 p l u).symm.trans (f.trans r.1))

theorem samples {z : Row} (e : Transfer.Periodic (fun t=>run z t 3)) :
    Transfer.Periodic (alarm (observe true z)) := by
  obtain ⟨m,p,l,g⟩ := e
  dsimp only at g
  have zt (t : Nat) (u : m≤t) (k : Nat) : run z (t+k*p) 3=run z t 3 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,g _ (by omega),ih]
  refine ⟨m,p,l,?_⟩
  intro i u
  simp only [alarm,observe,if_true]
  rw [show 69537*(i+p)+347=69537*i+347+69537*p by omega,
    show 69537*(i+p+1)+345=69537*(i+1)+345+69537*p by omega,zt _ (by omega),zt _ (by omega)]

variable {a : Bool} {w : List Bool}

theorem Infinite.column (v : Infinite (traceOn true a w) b) :
    ¬Transfer.Periodic (fun t=>run (board w a) t 3) :=
  fun e=>v.aperiodic (live true a w) (samples e)

theorem Infinite.spacing (v : Infinite (traceOn true a w) b) (n : Nat) :
    let z := run (board w a) 344
    let t := 69537*date b n+3
    Pulse.close z t ∧ ∀u,t<u → u<t+69537*gap (b+n) → ¬Pulse.close z u := by
  have r := v.reports (live true a w) n
  refine ⟨(Pulse.since a w _).mpr ⟨_,rfl,r.1⟩,?_⟩
  intro u l m g
  obtain ⟨j,rfl,f⟩ := (Pulse.since a w u).mp g
  have k := r.2 (j-date b n) (by omega) (by omega)
  rw [show date b n+(j-date b n)=j by omega] at k
  exact Bool.false_ne_true (k.symm.trans f)

theorem Infinite.late (v : Infinite (traceOn true a w) b) (t : Nat) :
    ∃u,t≤u ∧ Pulse.close (run (board w a) 344) u := by
  have z := after b t
  exact ⟨69537*date b t+3,by omega,(v.spacing t).1⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
