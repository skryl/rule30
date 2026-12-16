import Rule30.DoubleRelayBobbinTrackPulseCountColumn

/-! An unselected stream of independent packets. Every generated
X appendant produces one alarm. Absence of alarms entails an infinite
paired-counter run on this class of literal tapes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair detector wake column)
set_option Elab.async false

def baseTime (u : List Pair) := 560*slots u

theorem branches (u : List Pair) (q : Pair) (v : List Pair) (f : Edits) :
    let X := line (u++q::v) f
    let b := baseTime u
    let p := payload (f (slots u)) q
    step (X (b+505)) 3=q.1 ∧ step (X (b+534)) 4=q.2 ∧
    X (b+506) 3=p.1 ∧ X (b+535) 4=p.2 ∧ X (b+507) 2=p.1 ∧
    (detector.fires (X (b+555)) ↔ p.1=true ∧ p.2=true) := by
  have h := pins (installed _) f (here u q v)
  have j := result (installed _) f (here u q v)
  rw [verdict,Bool.and_eq_true] at j
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,j⟩

theorem unedited (u : List Pair) (q : Pair) (v : List Pair) :
    let X := run (row (u++q::v))
    let b := baseTime u
    X (b+506) 3=q.1 ∧ X (b+535) 4=q.2 ∧
    (detector.fires (X (b+555)) ↔ q=(true,true)) := by
  have h := branches u q v clean
  dsimp only [line,clean,payload,noneAt,Option.getD] at h
  rw [ordinary] at h
  refine ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.trans ?_⟩
  exact ⟨fun h => Prod.ext h.1 h.2,by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem reports (u : List Pair) (q : Pair) (v : List Pair) :
    let t := input (u++q::v)
    detector.fires (run (code.row t) (baseTime u+555)) ↔
      (after t (rank u q v+(born q).length)).tape=rest u v ++ double Cross.X := by
  dsimp only
  rw [passed]
  change detector.fires (run (row _) _) ↔ rest _ _ ++ issued q=_
  rw [(unedited u q v).2.2,List.append_cancel_left_eq,issued]
  by_cases e : q=(true,true)
  · simp [e]
  rw [if_neg e]
  exact iff_of_false e (by decide)

theorem triggers (w : List Pair) (t : Nat) :
    detector.fires (run (row w) t) ↔ ∃u v,w=u++(true,true)::v ∧ t=baseTime u+555 := by
  rw [exactDates]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨u,v,rfl,rfl⟩ := (whereAt _ _ _).mp h
    exact ⟨u,v,rfl,rfl⟩
  rintro ⟨u,v,rfl,rfl⟩
  exact ⟨_,here _ _ _,rfl⟩

theorem audible (w : List Pair) (s : Nat) :
    wake (column (run (row w))) s ↔ ∃u v,w=u++(true,true)::v ∧ s=baseTime u+539 := by
  have e := alone (installed w) clean s
  rw [ordinary,triggers] at e
  rw [e]
  exact exists_congr fun u => exists_congr fun v => and_congr_right fun _ => by omega

theorem correct (w : List Pair) :
    Halts CTS.next CTS.halted (initial (input w)) ↔ detector.eventually (code.row (input w)) := by
  change ends w ↔ detector.eventually (row w)
  rw [term]
  constructor
  · intro h
    obtain ⟨u,v,rfl⟩ := List.append_of_mem h
    exact ⟨_,(triggers _ _).mpr ⟨u,v,rfl,rfl⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨u,v,rfl,_⟩ := (triggers _ _).mp h
  simp

def checkpoint (w : List Pair) (k : Nat) :=
  (input w).length+(queue w).length+2*Cross.clock Cross.cancel (Cross.pair (hits w+1) 1) k

theorem grows (w : List Pair) (h : ¬detector.eventually (row w)) (k : Nat) :
    let n := Cross.raised 1 k
    k+1≤n ∧ after (input w) (checkpoint w k)=
      lift (Cross.first Cross.cancel (Cross.pair n n)) := by
  have a : (true,true)∉w := fun p => h ((correct w).mp ((term w).mpr p))
  rw [←List.count_pos_iff] at a
  have z : hits w=0 := by unfold hits;omega
  refine ⟨by have := Cross.more 1 k (by decide);omega,?_⟩
  rw [checkpoint,rounds,z]
  exact congrArg (fun s => lift (Cross.first Cross.cancel s)) (Cross.together 1 k)

theorem delayed (w : List Pair) (k d : Nat) (h : hits w=2^k*d) (o : d%2=1) :
    after (input w) (checkpoint w k)=lift (Cross.first Cross.cancel
      (Cross.pair (Cross.raised (hits w+1) k) (Cross.raised 1 k))) ∧
    (after (input w) (checkpoint w (k+2))).tape=[] := by
  have a : Cross.Gap (hits w+1) 1 (2^k*d) := Or.inl (by omega)
  rw [checkpoint,checkpoint,rounds,rounds,(Cross.through _ _ _ _ a).1,
    (Cross.trigger _ _ _ _ a o).2]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
