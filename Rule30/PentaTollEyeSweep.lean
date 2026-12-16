import Rule30.PentaTollEyeDispatch

/-! Any finite interval of physical slots has the same carry,
output tokens and alarm as the corresponding Triad read. -/
namespace Rule30.Penta.Toll.Eye
open Pitch (slide strip)
set_option Elab.async false
variable {Q : Type} (u : Station.Driver Q) {x : Row}

def hearing (x : Row) (j n : Nat) := ∃i,j≤i ∧ i<j+n ∧ u.eyeFlag x i=true

theorem hearStep (x : Row) (j n : Nat) :
    hearing u x j (n+1) ↔ u.eyeFlag x j=true ∨ hearing u x (j+1) n := by
  constructor
  · rintro ⟨i,l,g,a⟩
    by_cases e : i=j
    · exact .inl (e ▸ a)
    exact .inr ⟨i,by omega,by omega,a⟩
  rintro (a|⟨i,l,g,a⟩)
  · exact ⟨j,Nat.le_refl _,by omega,a⟩
  exact ⟨i,by omega,by omega,a⟩

theorem stepRead (x : Row) (j n : Nat) :
    Triad.read u.p (phase u x j) (received u x j (n+1))=
      let r := Triad.read u.p (phase u x (j+1)) (received u x (j+1) n)
      ⟨r.last,Pitch.emit u.p (phase u x j) (inlet u x j) ++ r.out,
        Pitch.alarm u.p (phase u x j) (inlet u x j) || r.high⟩ := by
  change Triad.read _ _ (strip (inlet u x j :: slide (inlet u x) (j+1) n))=_
  rw [Pitch.begin,continued]
  rfl

theorem sentStep (x : Row) (j n : Nat) :
    sentOut u x (u.D*j) (u.D*(n+1))=
      sentOut u x (u.D*j) u.D ++ sentOut u x (u.D*(j+1)) (u.D*n) := by
  rw [sentOut,Nat.mul_add,Nat.mul_one,Nat.add_comm (u.D*n),merge,Nat.mul_succ]

theorem sweep (e : u.fits x) (j n : Nat) :
    let r := Triad.read u.p (phase u x j) (received u x j n)
    r.last=phase u x (j+n) ∧
    r.out=sentOut u x (u.D*j) (u.D*n) ∧
    (r.high=true ↔ hearing u x j n) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨rfl,rfl,by simp [hearing,received,record,slide,strip,Triad.read];intros;omega⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (j+1)
    rw [stepRead,hearStep,sentStep,spelled u e,sounded u e]
    dsimp only
    rw [a,b,Bool.or_eq_true,c,show j+1+n=j+(n+1) by omega]
    simp

end Rule30.Penta.Toll.Eye
