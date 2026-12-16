import Rule30.DoubleRelayReelStationSirenRecover

/-! A clean pass returns to a 111 request in three rounds. Erasing
one moving cell returns it in two rounds. Both use identical controls.
Prove the exact detector semantics inside each interval, including
windows spanning the physical intervention. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
open HiddenTile.Holly.Home
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def hops (b : Bool) := if b then 2 else 3
def span (b : Bool) := period*hops b
def attempt (x : Row) (b : Bool) : Nat → Row :=
  if b then trial x (damage x) 102 else run x
def back (x : Row) (b : Bool) := if b then retry x else run x (span false)

variable {x : Row} {i t : Nat} {b : Bool}

theorem length (b : Bool) : 24456≤span b := by cases b <;> decide

theorem clean (g : Live x busy i high true) : Live (run x (span false)) busy (i+3) high true := by
  have e : run x (span false)=run (run (run x period) period) period := by
    rw [←run_add,←run_add];rfl
  rw [e]
  exact g.next.next.next

theorem feedback (g : Live x busy i high true) (b : Bool) :
    Live (back x b) busy (i+hops b) high true := by
  cases b <;> simp only [back,hops,if_true,Bool.false_eq_true,if_false]
  · exact clean g
  exact again g

theorem continued (x : Row) (b : Bool) (t : Nat) :
    attempt x b (span b+t)=run (back x b) t := by
  cases b
  · exact run_add _ _ _
  · rw [attempt,if_pos rfl,trial,if_neg (by have := length true;omega),back,if_pos rfl,retry,reset,
      ←run_add,←run_add,show span true+t-102=12126+(period+t) by unfold span period hops;simp;omega]

theorem firstSamples (x : Row) (b : Bool) (t : Nat) (l : t<668) :
    attempt x b t sensor=run x t sensor := by
  cases b
  · rfl
  rw [attempt,if_pos rfl,trial]
  split
  · rfl
  rw [before _ _ (by omega),show 102+(t-102)=t by omega]

theorem barrier {a d : Nat → Row} {e : Nat}
    (same : ∀s,s<e+668 → a s sensor=d s sensor)
    (blank : ∀u : Fin 10,d (e+(658+u.val)) sensor=false)
    (l : t<e) : observed a t ↔ observed d t := by
  by_cases z : t+4096≤e+668
  · constructor
    · intro h u hu
      rw [←same _ (by omega),h _ hu]
    · intro h u hu
      rw [same _ (by omega),h _ hu]
  let v := e+658-t
  obtain ⟨u,h⟩ := Nine.high v
  have r : v+u.val<4096 := by unfold v;omega
  have o : t+(v+u.val)=e+(658+u.val) := by unfold v;omega
  constructor
  · intro g
    rw [←g _ r,same _ (by omega),o,blank] at h
    contradiction
  intro g
  rw [←g _ r,o,blank] at h
  contradiction

private theorem plain (g : Live x busy i high true) (l : t<span false) :
    watch x t ↔ t=910 := by
  rw [g.heard]
  constructor
  · rintro ⟨k,e,a⟩
    have r : k=0 ∨ k=1 ∨ k=2 := by unfold moment period at e;rw [show span false=36684 by rfl] at l;omega
    rcases r with rfl|rfl|rfl
    · exact e
    · have q : marked (run x period) 0 := (shifted x 1 0).mp a
      exact False.elim ((by decide : ¬ (Feed.update (Feed.update high true) true).1=false)
        ((markedAt g.next).mp q))
    · have q := (shifted x 2 0).mp a
      rw [show period*2=period+period by omega,run_add] at q
      exact False.elim ((by decide : ¬ (Feed.update idle true).1=false)
        ((markedAt g.next.next).mp q))
  intro e
  exact ⟨0,e,(markedAt g).mpr rfl⟩

private theorem afterLoss (g : Live x busy i high true) (l : t<24354) :
    ¬watch (damage x) t := by
  by_cases a : t<12126
  · exact rejected g t a
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Wire.resume,←reset,(written g).heard]
  rintro ⟨k,z,r⟩
  have e : k=0 := by unfold moment period at z;omega
  rw [e,markedAt (written g)] at r
  exact (by decide : ¬(Feed.update idle true).1=false) r

private theorem missed (g : Live x busy i high true) (l : t<span true) :
    ¬observed (attempt x true) t ∧ ¬lamp.fires (attempt x true t) := by
  by_cases a : t<102
  · have e : ¬watch x t := fun z => by
      have := (plain g (by have := length false;omega)).mp z
      omega
    have p : observed (attempt x true) t ↔ watch x t := by
      constructor
      · intro w
        let v := 658-t
        obtain ⟨u,h⟩ := Nine.high v
        rw [←w _ (by unfold v;omega),show t+(v+u.val)=658+u.val by unfold v;omega,
          firstSamples _ _ _ (by omega),g.ready.blank] at h
        contradiction
      intro w
      exact False.elim (e w)
    rw [p,attempt,if_pos rfl,trial,if_pos a]
    exact ⟨e,fun z => e (lamp.confirmed z)⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [attempt,if_pos rfl,Wire.atTrial,trial,if_neg (by omega),Nat.add_sub_cancel_left]
  have r := afterLoss (t:=u) g (by rw [show span true=24456 by rfl] at l;omega)
  exact ⟨r,fun z => r (lamp.confirmed z)⟩

theorem accept (g : Live x busy i high true) (l : t<span b) :
    (observed (attempt x b) t ↔ t=910 ∧ b=false) ∧
    (lamp.fires (attempt x b t) ↔ t=910 ∧ b=false) := by
  cases b
  · have a : observed (attempt x false) t ↔ t=910 := plain g l
    have d : lamp.fires (attempt x false t) ↔ t=910 := (g.equivalent t).trans (plain g l)
    simp only [a,d,and_true]
  · exact ⟨iff_of_false (missed g l).1 (by simp),iff_of_false (missed g l).2 (by simp)⟩

end Rule30.DoubleRelay.Reel.Station.Siren
