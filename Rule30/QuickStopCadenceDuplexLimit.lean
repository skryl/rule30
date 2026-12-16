import Rule30.QuickStopCadenceDuplexLoop

/-! Exact failure on later repetitions. The same moving edit causes a genuine empty command, while the receiver stays quiet forever. A cone bound protects it from a whole eastern replacement. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Flare (Copy.flip)

variable {x y : Row} {k m n : Nat}

theorem copy (q : Neutral x) (a : ∀i,i≤35 → y i=x i) : Neutral y := by
  obtain ⟨i,u⟩ := q.2
  refine ⟨fun j => (a _ (by omega)).trans (q.1 j),i,?_⟩
  rw [←u]
  apply Twenty.equal_mod
  intro j l
  change j<35 at l
  rw [low_bit _ (by omega),low_bit _ (by omega),a _ (by omega)]

/-- The sender may replace the whole eastern tail on any one beat.
Once the receiver has entered its neutral class, or whenever it is
about to do so outside the light cone, the rhythm is protected. -/
theorem shield (s : Port.Queue.Stable x) (q : Neutral (run x (11*k)))
    (a : ∀ i : Int,i≤35+↑(11*(k-m):Nat) → y i=run x (11*m) i) :
    Port.Queue.Stable y := by
  let d := 11*(k-m)
  have w (i : Int) (e : i≤35) (t : Nat) (l : t≤d) :
      run y t i=run (run x (11*m)) t i :=
    light_cone (fun j _ h => a j (by unfold d at l;omega))
  have b : Neutral (run (run x (11*m)) d) := by
    have v := q.returned (m-k)
    rw [←run_add] at v ⊢
    rw [show 11*m+d=11*k+11*(m-k) by unfold d;omega]
    exact v
  have c := copy b (y:=run y d) (fun i e => w i e d (Nat.le_refl _))
  intro t
  by_cases h : t≤d
  · rw [w 3 (by decide) _ h,←run_add,s,idle,idle,show (11*m+t)%11=t%11 by omega]
  have r := c.running.1 (t-d)
  rw [←run_add,Nat.add_sub_of_le (by omega),idle,show (t-d)%11=t%11 by unfold d at *;omega] at r
  exact r

set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
theorem locked : Neutral (run base (11*54)) := by
  have h := (init false true).path (w:=35) (k:=54) (east _ _) (by decide) (by decide +kernel)
  exact h.1.neutral (i:=⟨0,by decide⟩) h.2.1 (by decide +kernel)

theorem late (h : 27≤m)
    (a : ∀ i : Int,i<53+↑(11*m:Nat) → y i=run base (11*m) i) :
    Port.Queue.Stable y :=
  shield silent locked (m:=m) (fun i e => a i (by omega))

theorem future (h : 1≤n) : Port.Queue.Stable (swap n) := by
  apply late (m:=32*n+4) (by omega)
  intro i e
  rw [swap,Copy.flip,if_neg (by unfold site time;omega),show time n=11*(32*n+4) by unfold time;omega]

theorem missed (h : 1≤n) (t : Nat) : watch n t 3=idle t := by
  rw [watch]
  split
  · exact silent _
  rw [future h,idle,idle,show (t-time n)%11=t%11 by unfold time at *;omega]

theorem noLateAlarm (h : 1≤n) (t : Nat) : ¬Tandem.alarm (watch n) t :=
  Tandem.quiet (fun i _ => missed h i)

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
