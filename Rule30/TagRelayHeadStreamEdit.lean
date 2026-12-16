import Rule30.TagRelayHeadStreamRead

/-! A physical intervention can split an infinite history only once.
The parts of the western sensor used by both long words lie outside
the cone of the edit on that turn. The modified register controls
all later turns, on exactly the original installed script. -/
namespace Rule30.TagRelay.Head.Stream
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix.Station (deck)
open Ivy.Fifo (Word)

structure Joined (x : Row) (ds : Word) (i j : Value) (k : Nat) (v : Bool) : Prop where
  base : Radix.Station.Ready x (control ds) 0 i
  next : Radix.Station.Ready (run (Stock.latch x k v) 2550) (control ds) (k+1) (mem ds j (k+1))

def observed (x : Row) (k : Nat) (v : Bool) (t : Nat) :=
  ∀r,r<67719 → edited x k v (t+r) sensor=run (Scope.reference target) (965+r) sensor

def markAfter (ds : Word) (i j : Value) (k t : Nat) :=
  ∃m,t=anchor m ∧ scheduled ds m ∧ poked ds i j k m=4

variable {x : Row} {a b c v : Bool} {ds : Word} {i j : Value} {k t m : Nat}

theorem Joined.stage (g : Joined x ds i j k v) (m : Nat) :
    Radix.Station.Ready (edited x k v (period*m)) (control ds) m (poked ds i j k m) := by
  induction m with
  | zero =>
    rw [edited,Stock.edit,if_pos (by unfold period;omega),poked,Stock.splice.old _ _ _ _ _ (by omega)]
    exact g.base
  | succ m ih =>
    rcases Nat.lt_trichotomy m k with b|rfl|b
    · rw [edited,Stock.edit,if_pos (by unfold period;omega),poked,Stock.splice.old _ _ _ _ _ (by omega)]
      exact atTurn g.base _
    · rw [show period*(m+1)=period*m+66987+2550 by unfold period;omega,
        edited,Stock.edit.after,poked.after ds i j (by omega)]
      exact g.next
    rw [Nat.mul_succ,edited,Stock.edit.post _ _ (by unfold period;omega),poked,
      Stock.splice.future _ _ _ _ _ (by omega),←same]
    exact ih.advance

theorem launch (x : Row) (k : Nat) (v : Bool) (m : Nat) :
    edited x k v (anchor m)=run (edited x k v (period*m)) 965 := by
  rw [edited,anchor]
  by_cases b : m≤k
  · rw [Stock.edit,if_pos (by unfold period;omega),Stock.edit,
      if_pos (by unfold period;omega),run_add]
  exact Stock.edit.post _ _ (by unfold period;omega) _

theorem column (x : Row) (k : Nat) (v : Bool) (m u : Nat) (l : u≤68683) :
    edited x k v (period*m+u) sensor=run (edited x k v (period*m)) u sensor := by
  rw [edited]
  by_cases b : k<m
  · rw [Stock.edit.post _ _ (by unfold period;omega)]
  conv => rhs;rw [Stock.edit,if_pos (by unfold period;omega),←run_add]
  by_cases d : period*m+u<period*k+66987
  · rw [Stock.edit,if_pos d]
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
  rw [e,Stock.edit.after,run_add]
  apply light_cone
  intro a _ z
  rw [Stock.latch,Hub.replace,if_neg (by unfold sensor at z;unfold period at *;omega)]

theorem Joined.cover (g : Joined x ds i j k v) :
    Permit.Cover (edited x k v) (poked ds i j k) where
  hears m u l := by
    have e := (g.stage m).round.signal.free.hears (t:=u) (by unfold rail;omega)
    rw [start,Fir.view_run,Fir.view,←run_add] at e
    rw [anchor,Nat.add_assoc,column _ _ _ _ _ (by omega)]
    exact e
  blank m := by rw [column _ _ _ _ _ (by decide)];exact (g.stage m).round.blank
  shows m l := by
    have a := (g.stage m).round
    rw [l] at a
    rw [launch]
    exact a.shows

theorem Joined.short (g : Joined x ds i j k v) (h : detector.fires (edited x k v t)) :
    ∃m,t=anchor m ∧ poked ds i j k m=4 := by
  by_cases b : t<period*k+66987
  · rw [edited,Stock.edit,if_pos b] at h
    obtain ⟨m,rfl,e⟩ := (g.base.spatial _).mp h
    rw [equiv] at e
    exact ⟨m,rfl,(Stock.splice.old _ _ _ _ _ (by unfold anchor period at *;omega)).trans e⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [edited,Stock.edit.after] at h
  apply (g.cover.vertical _).mp
  intro m l
  rw [Nat.add_assoc,edited,Stock.edit.after]
  exact confirmed h m l

theorem Joined.spatial (g : Joined x ds i j k v) (t : Nat) :
    alarm.fires (edited x k v t) ↔ markAfter ds i j k t := by
  constructor
  · intro d
    obtain ⟨m,rfl,e⟩ := g.short (Scope.short d)
    have w := (g.stage m).round
    rw [e] at w
    rw [launch] at d
    exact ⟨m,rfl,(target_iff ds m).mp (isolated ds m (Scope.window_map w d)),e⟩
  rintro ⟨m,rfl,h,e⟩
  have w := (g.stage m).round
  rw [e,(target_iff ds m).mpr h] at w
  rw [launch]
  exact Scope.show_window w

theorem Joined.temporal (g : Joined x ds i j k v) (t : Nat) :
    observed x k v t ↔ markAfter ds i j k t := by
  constructor
  · intro d
    have u : Permit.heard (edited x k v) t := fun r l =>
      (d r (by omega)).trans (confirmed (Scope.ref target).shows r l)
    obtain ⟨m,rfl,e⟩ := (g.cover.vertical _).mp u
    have w := (g.stage m).round
    rw [e] at w
    have z : heard (edited x k v (period*m)) 965 := by
      intro r l
      rw [←column _ _ _ _ _ (by omega),←Nat.add_assoc]
      exact d r l
    exact ⟨m,rfl,(target_iff ds m).mp (isolated ds m (Scope.heard_map w z)),e⟩
  rintro ⟨m,rfl,h,e⟩ r l
  have w := (g.stage m).round
  rw [e,(target_iff ds m).mpr h] at w
  rw [anchor,Nat.add_assoc,column _ _ _ _ _ (by omega)]
  exact Scope.show_temporal w r l

theorem Joined.future (g : Joined x ds i j k v) (l : k<m) :
    edited x k v (period*m+66987) 1184=read ds m (mem ds j m) := by
  have e := present (get (g.stage m))
  rw [poked.after _ _ _ l] at e
  rw [edited,Stock.edit.post _ _ (by unfold period;omega)]
  exact e

theorem Joined.controlBit (g : Joined x ds i j k v) (m : Nat) (u : Name) :
    (∀r : Nat,52118≤r → r≤67718 → edited x k v (anchor m+r) sensor=
      run (Scope.reference (command u)) (965+r) sensor) ↔ code ds m=u := by
  have w := (g.stage m).round
  rw [←tag] at w
  rw [←distinguish w (Scope.ref (command u))]
  unfold Scope.temporal
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  apply forall_congr'
  intro l
  rw [anchor,Nat.add_assoc,column _ _ _ _ _ (by omega)]

end Rule30.TagRelay.Head.Stream
