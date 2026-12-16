import Rule30.TagRelayScope

/-! Test the launch of label 4 and its actual controller with one
contiguous word. No knowledge of phase is required to test a start.
If no other controller in a family has the same map, this identifies
exactly the intended label-and-command turns. -/
namespace Rule30.TagRelay.Scope
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open HiddenTile.Holly.Home.Radix.Station (Program Ready maps Round)

def reference (q : Control) := probe q (fun _ => false) 4

def alarm (q : Control) : Detector where
  start := -68568
  pattern := List.ofFn fun i : Fin 68086 => run (reference q) 965 (-68568+↑i.val)
  nonempty := by intro u;have a := congrArg List.length u;rw [List.length_ofFn,List.length_nil] at a;omega

def heard (q : Control) (x : Row) (t : Nat) :=
  ∀k : Nat,k<67719 → run x (t+k) sensor=run (reference q) (965+k) sensor

def singled (q : Control) (p : Program) := ∀j,(p j).next=q.next → p j=q

variable {p : Program} {q c : Control} {x y : Row} {i : Value} {t n : Nat}

theorem ref (q : Control) : Round (reference q) 4 q (fun _ => false) := tested ..

theorem window_iff (q : Control) (x : Row) :
    (alarm q).fires x ↔ ∀j : Int,-68568≤j → j< -482 → x j=run (reference q) 965 j := by
  simp only [Detector.fires,alarm,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j a b
    have e := h ⟨(j+68568).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at e
    rwa [show (-68568:Int)+↑(j+68568).toNat=j by omega] at e
  intro h j
  have a := j.isLt
  simp only [List.length_ofFn] at a
  exact h _ (by omega) (by omega)

theorem short (h : (alarm q).fires x) : detector.fires x := by
  rw [fires]
  intro j a b
  rw [(window_iff _ _).mp h _ (by omega) (by omega)]
  exact (fires _).mp (ref q).shows _ a b

theorem quick (h : heard q x t) : found x t := by
  intro k l
  exact (h k (by omega)).trans (confirmed (ref q).shows k l)

theorem window_map (g : Round x 4 c y) (h : (alarm q).fires (run x 965)) :
    c.next=q.next := table g (ref q) (fun _ a b => (window_iff _ _).mp h _ a (by omega))

theorem heard_map (g : Round x 4 c y) (h : heard q x 965) :
    c.next=q.next := identifies g (ref q) (fun _ _ l => h _ (by omega))

theorem show_window (g : Round x 4 q y) : (alarm q).fires (run x 965) :=
  (window_iff _ _).mpr (fun _ a b => window g (ref q) a b)

theorem show_temporal (g : Round x 4 q y) : heard q x 965 := by
  intro u m
  by_cases b : 52118≤u
  · exact same_time g (ref q) _ b (by omega)
  have e := g.signal.free.hears (t:=u) (by unfold rail;omega)
  have v := (ref q).signal.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,←run_add,Fir.view] at e v
  exact e.trans v.symm

theorem spatial_iff (g : Ready x p n i) (r : singled q p) (t : Nat) :
    (alarm q).fires (run x t) ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 ∧ p (n+k)=q := by
  constructor
  · intro u
    obtain ⟨k,rfl,a⟩ := (g.spatial _).mp (short u)
    have h := (g.after k).round
    rw [a] at h
    rw [anchor,run_add] at u
    exact ⟨k,rfl,a,r _ (window_map h u)⟩
  rintro ⟨k,rfl,a,b⟩
  have h := (g.after k).round
  rw [a,b] at h
  rw [anchor,run_add]
  exact show_window h

theorem temporal_iff (g : Ready x p n i) (r : singled q p) (t : Nat) :
    heard q x t ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 ∧ p (n+k)=q := by
  constructor
  · intro u
    obtain ⟨k,rfl,a⟩ := (g.vertical _).mp (quick u)
    have h := (g.after k).round
    rw [a] at h
    have d : heard q (orbit x k) 965 := by
      intro j l
      rw [Home.orbit,←run_add,←Nat.add_assoc]
      exact u j l
    exact ⟨k,rfl,a,r _ (heard_map h d)⟩
  rintro ⟨k,rfl,a,b⟩ j l
  have h := (g.after k).round
  rw [a,b] at h
  rw [anchor,Nat.add_assoc,run_add]
  exact show_temporal h j l

end Rule30.TagRelay.Scope
