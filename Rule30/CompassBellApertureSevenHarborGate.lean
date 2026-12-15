import Rule30.CompassBellApertureSevenHarborCheck
import Rule30.CompassBellApertureSevenSpringEffect

namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Motion

def detector : Detector := ⟨-2,[false,false,true,false,true,true],by decide⟩

theorem word (s : Row) :
    detector.fires s ↔ s (-2)=false ∧ s (-1)=false ∧ s 0=true ∧
      s 1=false ∧ s 2=true ∧ s 3=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,
      h ⟨3,by decide⟩,h ⟨4,by decide⟩,h ⟨5,by decide⟩⟩
  rintro ⟨a,b,c,d,e,f⟩ ⟨k,hk⟩
  change k<6 at hk
  match k with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f
  | _+6 => omega

theorem when (t x : Nat) :
    detector.fires (build (rail t) x) ↔
      t%15=13 ∧ x.testBit 0=false ∧ x.testBit 1=true ∧ x.testBit 2=true := by
  rw [word,←phase,and_assoc,and_assoc]
  rfl

theorem move (t x : Nat) (h : clock t=false → x.testBit 0=false) :
    step (build (rail t) x)=build (rail (t+1)) (tick (clock t) x) := by
  rw [←restore t,Control.one _ _ _ h]

theorem walk {n t x : Nat} (h : legal (advance t n) x=true) :
    run (build (rail t) x) n=build (rail (t+n)) (result (advance t n) x) ∧
      ∀ j<n, ∃ y, run (build (rail t) x) j=build (rail (t+j)) y := by
  induction n generalizing t x with
  | zero => exact ⟨rfl,by intro j f;omega⟩
  | succ n ih =>
    rw [advance,legal,Bool.and_eq_true] at h
    have safe : clock t=false → x.testBit 0=false := by
      intro m
      simpa [Op.ok,m] using h.1
    have m : run (build (rail t) x) 1=build (rail (t+1)) (tick (clock t) x) :=
      move t x safe
    obtain ⟨a,b⟩ := ih h.2
    constructor
    · rw [advance,result,show n+1=1+n by omega,run_add,m,show t+(1+n)=t+1+n by omega]
      exact a
    intro j hj
    cases j with
    | zero => exact ⟨_,rfl⟩
    | succ j =>
      rw [show j+1=1+j by omega,run_add,m,show t+(1+j)=t+1+j by omega]
      exact b j (by omega)

theorem change (r : Rail) (x : Nat) (e : Bool) :
    Spring.replace e (build r x) 3=build r (toggle e x) := by
  cases e
  · rfl
  rw [Spring.replace,if_pos rfl,toggle,if_pos rfl]
  funext i
  rw [flip]
  by_cases h : 1≤i
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
    rw [Control.right,Control.right,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases p : k=2
    · subst k;rw [if_pos (by decide)];simp
    rw [if_neg (by omega)]
    simp [p,Ne.symm p]
  rw [if_neg (by omega),build,build,if_pos (by omega),if_pos (by omega)]

end Rule30.Watched.Control.Seven.Edge.Harbor
