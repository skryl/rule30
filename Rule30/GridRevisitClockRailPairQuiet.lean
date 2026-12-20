import Rule30.GridRevisitClockRailCounterTest

/-!
One fixed column, two time samples. In an idle run the value 1
can never be followed 10,695 ticks later by 0. The last six
ticks before the checkerboard takes over require a separate check.
-/
namespace Rule30.Grid.Revisit.ClockRail.Pair
open Cap
open HiddenTile.Restart (Past Bar)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1500

variable {x y : Row} {w p r t m : Nat}

def rings (x : Row) := ∃t,Rule30.run x t (-6)=true ∧ Rule30.run x (t+10695) (-6)=false

def nominal (p r t : Nat) := idle (p+t) ((-227-↑r+↑t:Int)%713).toNat

theorem repeats (p r t : Nat) : nominal p r (t+10695)=nominal p r t := by
  simp only [nominal,idle]
  rw [←phase,←phase (p+t),show (p+(t+10695))%15=(p+t)%15 by omega,
      show (-227-↑r+↑(t+10695:Nat):Int)%713=(-227-↑r+↑t:Int)%713 by omega]

def verify (w : Nat) : Nat → Bool
  | 0 => true
  | t+1 => (w.testBit (923+t) || !(idle (8+(231-t)) (486+(231-t)))) &&
      verify (HiddenTile.tick w) t

set_option maxHeartbeats 20000000 in
theorem valid : verify stamp 232=true := by decide +kernel

theorem inside (h : last w m x) (g : verify w m=true) (a : m≤232) (l : t<m)
    (e : idle (8+(232-m+t)) (486+(232-m+t))=true) :
    Rule30.run x t (-6)=true := by
  induction m generalizing w x t with
  | zero => omega
  | succ m ih =>
    rw [verify,Bool.and_eq_true] at g
    cases t with
    | zero =>
      have b := h (923+m) (by omega)
      rw [show -928-↑(m+1:Nat)+↑(923+m:Nat)=(-6:Int) by omega] at b
      rw [Rule30.run,b]
      rw [show 232-(m+1)+0=231-m by omega] at e
      have q := g.1
      rwa [e,Bool.not_true,Bool.or_false] at q
    | succ t =>
      rw [Nat.add_comm t,run_add]
      rw [show 232-(m+1)+(t+1)=232-m+t by omega] at e
      exact ih (Cap.step h) g.2 (by omega) (by omega) e

theorem done (h : Idle y p r) : Past (Rule30.run (close y p r) (r+232)) 1 := by
  rw [run_add]
  have z := (restore (t:=232) (w:=stamp) h.endWord verified).2
  intro i l
  by_cases g : -928≤i
  · have e := z (i+928).toNat (by omega)
    rw [show -928+↑(i+928).toNat=i by omega] at e
    rw [e,wall ⟨(i+928).toNat,by omega⟩]
    simp only [show (i+928).toNat%2=0 ↔ i%2=0 by omega]
  have b : Bar (Rule30.run (close y p r) r) 0 (i-232) (-928) :=
    fun j _ a => h.west j (by omega)
  exact b.move (by decide) 232 i (by omega) (by omega)

theorem closing (h : Idle y p r) (a : r≤t)
    (e : nominal p r t=true) : Rule30.run (close y p r) t (-6)=true := by
  by_cases g : t<r+232
  · have q : idle (8+(232-232+(t-r))) (486+(232-232+(t-r)))=true := by
      have z := h.aligned
      rw [nominal,idle,←phase] at e
      rw [idle,←phase,show (8+(232-232+(t-r)))%15=(p+t)%15 by omega,
        show (486+(232-232+(t-r)))%713=((-227-↑r+↑t:Int)%713).toNat%713 by omega]
      exact e
    rw [show t=r+(t-r) by omega,run_add]
    exact inside (m:=232) h.endWord valid (by decide) (by omega) q
  let n := t-(r+232)
  have u : Bar (Rule30.run (close y p r) (r+232)) 0 (-6-↑n) 0 :=
    fun j _ a => done h j (by omega)
  rw [show t=r+232+n by unfold n;omega,run_add]
  simpa only [Nat.zero_add] using u.move (by decide) n (-6) (by omega) (by decide)


theorem before (h : Idle y p r) (g : t≤r) :
    Rule30.run (close y p r) t (-6)=nominal p r t := by
  rw [front p (by omega),h.exact t g _ (by omega) (by omega),
    show -233-↑r+↑t- -6=(-227-↑r+↑t:Int) by omega]
  rfl

theorem silent (h : Idle y p r) : ¬rings (close y p r) := by
  rintro ⟨t,g,z⟩
  suffices Rule30.run (close y p r) (t+10695) (-6)=true by
    rw [this] at z; contradiction
  by_cases a : t≤r
  · rw [before h a] at g
    by_cases b : t+10695≤r
    · exact (before h b).trans ((repeats p r t).trans g)
    exact closing h (by omega) ((repeats p r t).trans g)
  let n := t+10695-(r+232)
  have u : Bar (Rule30.run (close y p r) (r+232)) 0 (-6-↑n) 0 :=
    fun j _ a => done h j (by omega)
  rw [show t+10695=r+232+n by unfold n;omega,run_add]
  simpa only [Nat.zero_add] using u.move (by decide) n (-6) (by omega) (by decide)

end Rule30.Grid.Revisit.ClockRail.Pair
