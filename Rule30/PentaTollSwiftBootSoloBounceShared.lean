import Rule30.PentaTollSwiftBootSoloBounceTest
import Rule30.PentaTollSwiftBootSoloRoute

/-! Independent initial counts with exactly the same eastern
tail. At the end of the first turn the entire western side and
pickup agree. A later difference comes back through the east
and changes the dates of the next two-counter reversal. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

theorem one {x : Trace} (h : Live x) (v : Valid x 0 (Transfer.word 1 0) 7) :
    (∀i,i<5 → alarm x i=false) ∧ alarm x 5=true ∧
      pending x 0 (Transfer.word 1 0) 7=Transfer.word 2 0 := by
  rw [show 7=Transfer.width 1 0+2 from rfl,split] at v
  obtain ⟨a,w,r⟩ := transfer h (initial _) v.1
  have g := v.2
  rw [w] at g
  obtain ⟨_,m,s,_⟩ := reverse h a g
  rw [show 7=Transfer.width 1 0+2 from rfl,compose,w,m]
  refine ⟨?_,s,rfl⟩
  intro i l
  simpa only [Nat.zero_add] using r i l

def Shared (w : List Bool) :=
  Valid (trial true true w 9) 0 (Transfer.word 0 0) 9 ∧
    Valid (trial true false w 7) 0 (Transfer.word 1 0) 7

def board (w : List Bool) (b : Bool) := (station true).raw b w

variable {w : List Bool}

theorem Shared.seven (v : Shared w) :
    let x := board w false
    (run x 348032 3=true ∧ run x 417567 3=true) ∧
      reportAt true (run x 347685) ∧
      (∀t,t<347685 → ¬reportAt true (run x t)) ∧
      pending (observe true x) 0 (Transfer.word 1 0) 7=Transfer.word 2 0 := by
  obtain ⟨e,r,m⟩ := one (live true false w) ((test true false w _ _).mp v.2)
  refine ⟨(lamps _ 5).mp r,(report_iff true false w _).mpr ⟨5,rfl,r⟩,?_,m⟩
  intro t l g
  obtain ⟨j,rfl,h⟩ := (report_iff true false w t).mp g
  exact Bool.false_ne_true ((e j (by omega)).symm.trans h)

theorem Shared.report (v : Shared w) (b : Bool) :
    let x := board w b
    (reportAt true x ↔ b=true) ∧
      let t := if b then 486759 else 347685
      reportAt true (run x t) ∧ ∀i,0<i → i<t → ¬reportAt true (run x i) := by
  cases b
  · obtain ⟨_,r,m,_⟩ := v.seven
    exact ⟨iff_of_false (m 0 (by decide)) Bool.false_ne_true,r,fun _ _ e=>m _ e⟩
  obtain ⟨_,_,p,q,e,_⟩ := nine _ _ v.1
  exact ⟨iff_of_true p rfl,q,e⟩

theorem unique (w : List Bool) (i : Int) : board w true i≠board w false i ↔ i=220 := by
  rw [board,board,(station true).installed,(station true).installed,Attach.encode,Attach.encode,
    Attach.row,Attach.row]
  split
  · simp;omega
  rw [Loop.row,Loop.row]
  split
  · simp;omega
  split
  · simp_all
  simp_all

theorem first {x : Trace} {b : Bool}
    (v : Valid x 0 (Transfer.word (if b then 0 else 1) 0) (if b then 9 else 7)) :
    x.pickup 1=false ∧ x.pickup 2=b := by
  cases b
  · exact ⟨(Option.some.inj (v 1 (by decide))).symm,(Option.some.inj (v 2 (by decide))).symm⟩
  exact ⟨(Option.some.inj (v 1 (by decide))).symm,(Option.some.inj (v 2 (by decide))).symm⟩

theorem Shared.bits (v : Shared w) (b : Bool) :
    seen (board w b) 1=true ∧ seen (board w b) 2=(!b) := by
  have h : Valid (traceOn true b w) 0 (Transfer.word (if b then 0 else 1) 0)
      (if b then 9 else 7) := by
    apply (test _ _ _ _ _).mp
    cases b
    · exact v.2
    exact v.1
  have f := first (b:=b) h
  simp only [traceOn,observe,input,if_true] at f
  have g := congrArg Bool.not f.1
  have r := congrArg Bool.not f.2
  rw [Bool.not_not,Bool.not_false] at g
  rw [Bool.not_not] at r
  exact ⟨g,r⟩

theorem Shared.common (v : Shared w) (i : Int) (l : i≤220) :
    run (board w true) 69537 i=run (board w false) 69537 i := by
  by_cases e : i=220
  · subst i
    exact (v.bits true).1.trans (v.bits false).1.symm
  have r := (station true).orbit true w 1
  have s := (station true).orbit false w 1
  have f (b : Bool) : (station true).phase ((station true).raw b w) 1=true := rfl
  dsimp only at r s
  rw [show 69537=69537*1 by decide,board,board,r,s,f,f]
  simp only [Attach.board,if_pos (show i<220 by omega)]

theorem Shared.route (v : Shared w) : Direct.Through (board w true) (board w false) 220 1 := by
  apply Direct.route 1 (unique w) v.common
  rw [(v.bits true).2,(v.bits false).2]
  decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
