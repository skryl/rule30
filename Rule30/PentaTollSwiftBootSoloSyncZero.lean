import Rule30.PentaTollSwiftBootSoloSyncPlate
import Rule30.PentaTollSwiftBootSoloPhaseTest
import Rule30.PentaTollSwiftBootSoloRecurrence

/-! The zero test has a single stationary spatial detector and a
second implementation reading two fixed sites at fixed relative
times. Applying the detector twice a fixed distance apart gives
the exact transfer report with no absolute clock or turn count. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
open Down (zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def detector := plate Down.control false false
def single (x : Row) := clock x ∧ run x 348 3=true
def paired (x : Row) := single x ∧ run x (69537+348) 3=true

variable (a : Bool) (w : List Bool)

theorem edge (t : Nat) :
    let x := Down.control.raw a w
    detector.fires (run x t) ↔ ∃k,t=69537*k ∧ zero x k=true := by
  have f := fires Down.control false false a w t
  dsimp only at f ⊢
  rw [detector,f]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  rw [((Down.live a w) k).2.2,Down.q]
  simp

theorem observe (t : Nat) :
    let x := Down.control.raw a w
    single (run x t) ↔ detector.fires (run x t) := by
  have f := edge a w t
  dsimp only at f ⊢
  rw [f,single,←run_add,Down.control.installed,dates]
  constructor
  · rintro ⟨⟨k,rfl⟩,h⟩
    exact ⟨k,rfl,h⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨⟨k,rfl⟩,h⟩

theorem pair (t : Nat) :
    let x := Down.control.raw a w
    paired (run x t) ↔ ∃k,t=69537*k ∧ Transfer.alarm x k=true := by
  have f := edge a w t
  have h := observe a w t
  dsimp only at f h ⊢
  rw [paired,h,f,←run_add]
  constructor
  · rintro ⟨⟨k,rfl,g⟩,u⟩
    rw [←Nat.add_assoc,←Nat.mul_succ] at u
    exact ⟨k,rfl,Bool.and_eq_true_iff.mpr ⟨g,u⟩⟩
  rintro ⟨k,rfl,e⟩
  rw [←Nat.add_assoc,←Nat.mul_succ]
  have g := Bool.and_eq_true_iff.mp e
  exact ⟨⟨k,rfl,g.1⟩,g.2⟩

theorem twice (t : Nat) :
    let x := Down.control.raw a w
    paired (run x t) ↔ detector.fires (run x t) ∧ detector.fires (run x (t+69537)) := by
  have f := pair a w t
  have h := edge a w t
  have g := edge a w (t+69537)
  dsimp only at f h g ⊢
  rw [f,h,g]
  constructor
  · rintro ⟨k,rfl,e⟩
    have s := Bool.and_eq_true_iff.mp e
    exact ⟨⟨k,rfl,s.1⟩,⟨k+1,by omega,s.2⟩⟩
  rintro ⟨⟨k,rfl,e⟩,⟨j,u,v⟩⟩
  rw [show j=k+1 by omega] at v
  exact ⟨k,rfl,Bool.and_eq_true_iff.mpr ⟨e,v⟩⟩

theorem countdown (n : Nat) (v : Down.Tape (Down.control.trial (Down.wait n+1) a w) 0 n) :
    let x := Down.control.raw a w
    detector.fires (run x (69537*Down.wait n)) ∧
      ∀t,t<69537*Down.wait n → ¬detector.fires (run x t) := by
  obtain ⟨h,g⟩ := (Down.test _ _ _).mp v
  obtain ⟨r,e⟩ := Down.alarm a w n h g
  refine ⟨(edge _ _ _).mpr ⟨_,rfl,r⟩,?_⟩
  intro t l u
  obtain ⟨k,rfl,f⟩ := (edge a w t).mp u
  exact Bool.false_ne_true ((e k (by omega)).symm.trans f)

theorem move (m n : Nat)
    (v : Transfer.Ordered (Down.control.trial (Transfer.duration m n) a w) 0 m n) :
    let x := Down.control.raw a w
    let d := Transfer.width m n*m
    paired (run x (69537*d)) ∧ ∀t,t<69537*d → ¬paired (run x t) := by
  obtain ⟨_,r,e⟩ := Transfer.physical a w m n ((Transfer.test _ _ _ _).mp v)
  refine ⟨(pair _ _ _).mpr ⟨_,rfl,r⟩,?_⟩
  intro t l u
  obtain ⟨k,rfl,f⟩ := (pair a w t).mp u
  exact Bool.false_ne_true ((e k (by omega)).symm.trans f)

theorem episode (b n : Nat) (v : Transfer.Infinite (Down.control.raw a w) b) :
    let x := Down.control.raw a w
    let start := 69537*Transfer.date b n
    let stop := 69537*Transfer.date b (n+1)
    paired (run x start) ∧ ∀t,start<t → t<stop → ¬paired (run x t) := by
  have r := v.reports (Transfer.live a w) n
  refine ⟨(pair _ _ _).mpr ⟨_,rfl,r.1⟩,?_⟩
  intro t l u g
  obtain ⟨j,rfl,f⟩ := (pair a w t).mp g
  rw [Transfer.date] at u
  have e := r.2 (j-Transfer.date b n) (by omega) (by omega)
  rw [show Transfer.date b n+(j-Transfer.date b n)=j by omega] at e
  exact Bool.false_ne_true (e.symm.trans f)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
