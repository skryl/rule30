import Rule30.PentaTollSwiftBootSoloBounceMachine
import Rule30.PentaTollSwiftBootSoloBouncePhysical

/-! Finite tests on either physical station. In particular a
nine-turn ordered trace on the complemented station gives two
exact reports on site 3 and a queue whose source counter is two. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

variable (inv a : Bool) (w : List Bool)

def trial (n : Nat) := observe inv ((station inv).trial n a w)
def traceOn := observe inv ((station inv).raw a w)

theorem same (n j : Nat) (l : j<n) :
    (trial inv a w n).pickup j=(traceOn inv a w).pickup j ∧
      send (trial inv a w n) j=send (traceOn inv a w) j := by
  let p := station inv
  have z := p.finite n a w j (by omega)
  obtain ⟨r,h,u,_⟩ := p.contacts n a w j l
  have e := cone (p.agrees n a w)
  have t := e (69537*j+345) 3 (by omega)
  have f := e (69537*j+347) 4 (by omega)
  have g := e (69537*j+347) 3 (by omega)
  unfold p at *
  simp only [trial,traceOn,send,observe,z,r,h,u,t,f,g,and_self]

theorem pendingEq (seed : List Bool) (n j : Nat) (l : j≤n) :
    pending (trial inv a w n) 0 seed j=pending (traceOn inv a w) 0 seed j := by
  induction j with
  | zero => rw [pending,pending]
  | succ j ih =>
    rw [pending,pending,ih (by omega),(same inv a w n _ (by omega)).2]

theorem test (seed : List Bool) (n : Nat) :
    Valid (trial inv a w n) 0 seed n ↔ Valid (traceOn inv a w) 0 seed n := by
  constructor <;> intro f j l <;> have t := f j l
  · rw [pendingEq _ _ _ _ _ _ (by omega),(same inv a w n _ (by omega)).1] at t
    exact t
  rw [pendingEq _ _ _ _ _ _ (by omega),(same inv a w n _ (by omega)).1]
  exact t

theorem lamps (x : Row) (j : Nat) :
    alarm (observe true x) j=true ↔
      run x (69537*j+347) 3=true ∧ run x (69537*(j+1)+345) 3=true := by
  simp only [alarm,observe,if_true,Bool.and_eq_true]

theorem nine (v : Valid (trial true a w 9) 0 (Transfer.word 0 0) 9) :
    let x := (station true).raw a w
    (run x 347 3=true ∧ run x 69882 3=true) ∧
      (run x 487106 3=true ∧ run x 556641 3=true) ∧
      reportAt true x ∧ reportAt true (run x 486759) ∧
      (∀t,0<t → t<486759 → ¬reportAt true (run x t)) ∧
      pending (observe true x) 0 (Transfer.word 0 0) 9=Transfer.word 2 0 := by
  obtain ⟨r,clear,z,s⟩ := two (live true a w) ((test true a w _ _).mp v)
  refine ⟨(lamps _ 0).mp r,(lamps _ 7).mp z,?_,?_,?_,s⟩
  · exact (report_iff true a w 0).mpr ⟨0,rfl,r⟩
  · exact (report_iff true a w _).mpr ⟨7,rfl,z⟩
  intro t l u g
  obtain ⟨j,rfl,h⟩ := (report_iff true a w t).mp g
  exact Bool.false_ne_true ((clear j (by omega) (by omega)).symm.trans h)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
