import Rule30.CopperGuardChallenge

/-!
A uniform one-bit readout for every challenge. The same decision
appears on a physical westbound 01. For long runs of flags a
single-bit veto controls an increasing westward interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (Panel)
open Siren (Tape train)
open Copper (view pair lag site)
open Ruler (frame)

variable (q : Panel) (j n : Nat)

def test := q.P*shift j n

def probe (x : Row) := frame x (test q j n) (q.tap (j+1))=false

theorem readout (u : Tape) :
    let x := q.deck j (render u)
    let y := frame x (test q j n)
    q.clear (j+1) y=true ∧
    (probe q j n x ↔ u.head?=some none) ∧
    (pair y q.source (q.distance (j+1)/2) ↔ u.head?=some none) ∧
    (run y (lag q (j+1)) (site q (j+1))=true ↔ u.head?=some none) := by
  let y := frame (q.deck j (render u)) (test q j n)
  have e : (q.touch y (j+1) ∧ u.head?≠some none) ∨
      (∃ l, j+3≤l ∧ q.touch y l ∧ u.head?=some none) := by
    unfold y
    rcases u with _|⟨_|b,v⟩
    · exact .inl ⟨vacant q j n,by simp⟩
    · obtain ⟨l,a,h⟩ := positive q j n ([true,true,false]++render v)
      exact .inr ⟨l,a,h,rfl⟩
    exact .inl ⟨Copper.low q j (trail n) ([false,true,b]++render v),by simp⟩
  change q.clear _ y=true ∧ (y (q.tap (j+1))=false ↔ _) ∧ _ ∧ _
  rcases e with ⟨a,b⟩|⟨l,z,h,f⟩
  · have c := Copper.pulse q y (j+1) _ a (Or.inr rfl)
    have d := Copper.passage q y _ a.1
    exact ⟨a.1,by simp [a.2,b],by simpa only [Nat.lt_irrefl,iff_false,b] using c,
      by rw [d,a.2];simp [b]⟩
  obtain ⟨_,c,d,_⟩ := Copper.reach q y (j+1) _ h z
  exact ⟨c,iff_of_true d f,iff_of_true ((Copper.pulse q y _ _ h (Or.inl z)).mpr (by omega)) f,
    iff_of_true (by rw [Copper.passage _ _ _ c,d];rfl) f⟩

theorem distance :
    12*n+11≤Copper.depth q (j+1) (j+12*(n+1)) := by
  have h := Copper.spacing q (j+1) (12*n+11)
  rw [show j+1+(12*n+11)=j+12*(n+1) by omega] at h
  unfold Copper.depth;omega

theorem veto (u : Tape) (i : Nat) (h : 2*i<12*n+11) :
    let x := q.deck j (render (train (n+1)++u))
    let y := frame x (test q j n)
    let r := q.tap (j+1)
    Copper.west y r i=false ∧ Copper.west (Copper.flip y r) r i=true := by
  have e := depth q j n u
  have a := distance q j n
  have c := (Copper.reach q _ (j+1) _ e (by omega)).2.2.1
  have g := Copper.transmit q (j+1) _ e (by omega) 0 i (by omega) (by omega)
  simp only [Int.natCast_zero,Int.add_zero,run,decide_eq_false (by omega :
    2*i≠Copper.depth q (j+1) (j+12*(n+1))),c,Bool.false_xor] at g
  exact ⟨g.1,g.2.trans (by rw [g.1];rfl)⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
