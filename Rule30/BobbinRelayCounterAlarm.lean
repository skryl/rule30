import Rule30.BobbinRelayCounterStage
import Rule30.HiddenTileHollySerialCode
import Rule30.DoubleLiveRoutePaths

/-!
An independent first date for each CM2 instruction. All later
releases within the installed bound repeat a HALT. Horizontal
and vertical detectors are exact at every tick and require no
stage schedule. Both common periodic exteriors are explicit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Atom)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m k j n t : Nat} {q : Label m} {v : Atom m → Bool}

def program (p : Table m) (s : State m) (n : Nat) := stages s.pc (readout p s) n
def encoding (p : Table m) (q : Label m) (h : Nat) :=
  Serial.encode (fun w => program p (Paths.parse q w) (h+1)) (fun _ => mark .low)
def board (p : Table m) (s : State m) (h : Nat) :=
  (encoding p s.pc h).row (Paths.input s.x s.y)
def date (q : Label m) (j : Nat) := anchor (clock q (j+1))
def rings (p : Table m) (s : State m) (h t : Nat) :=
  ∃j,j≤h ∧ t=date s.pc j ∧ stopped p (iterateSource (Two.step p) s j)

theorem spare (q : Label m) (v : Atom m → Bool) (l : j≤n) :
    ∃c,stages q v n=stages q v j++c := by
  induction l with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨c,e⟩ := ih
    exact ⟨c++_,by rw [stages,e,List.append_assoc]⟩

theorem snapshot (p : Table m) (s : State m) (l : j≤n) :
    Serial.value (program p s n) (mark .low) (clock s.pc j)=mark (before p s j) := by
  obtain ⟨c,r⟩ := spare s.pc (readout p s) l
  rw [program,r,←timing s.pc (readout p s) j,atLeft (Nat.le_refl _),complete,done]

theorem only (p : Table m) (s : State m) (a : k≤clock s.pc n)
    (e : Serial.value (program p s n) (mark .low) k=4) :
    ∃j,j<n ∧ k=clock s.pc (j+1) ∧ stopped p (iterateSource (Two.step p) s j) := by
  induction n with
  | zero =>
    have u : k=0 := Nat.eq_zero_of_le_zero a
    subst k
    exact False.elim ((by decide : mark .low≠4) e)
  | succ n ih =>
    by_cases l : k≤clock s.pc n
    · rw [program,stages,atLeft (by rwa [timing])] at e
      obtain ⟨i,r,u,w⟩ := ih l e
      exact ⟨i,by omega,u,w⟩
    by_cases h : k=clock s.pc (n+1)
    · rw [h,snapshot p s (Nat.le_refl _),marked,before,actual_bell] at e
      exact ⟨n,by omega,h,e⟩
    have c := elapsed s.pc (readout p s) n
    rw [program,stages,atRight (by rw [timing];omega),timing,done,stage,
      atLeft (by omega)] at e
    exact False.elim (working _ _ _ _ _ (by omega) e)

theorem criterion (p : Table m) (s : State m) (h t : Nat) :
    (∃k,k≤(program p s (h+1)).length ∧ t=anchor k ∧
       Serial.value (program p s (h+1)) (mark .low) k=4) ↔ rings p s h t := by
  constructor
  · rintro ⟨k,l,rfl,e⟩
    rw [program,timing] at l
    obtain ⟨i,q,rfl,a⟩ := only p s l e
    exact ⟨i,by omega,rfl,a⟩
  rintro ⟨i,l,rfl,e⟩
  refine ⟨clock s.pc (i+1),by rw [program,timing];exact ordered _ (by omega),rfl,?_⟩
  rw [snapshot p s (by omega),marked,before,actual_bell]
  exact e

theorem loaded (p : Table m) (s : State m) (h : Nat) :
    Serial.Loaded (board p s h) (program p s (h+1)) (mark .low) := by
  have u := Serial.loaded (fun w => program p (Paths.parse s.pc w) (h+1))
    (fun _ => mark .low) (Paths.input s.x s.y)
  have e : Paths.parse s.pc (Paths.input s.x s.y)=s := by
    simp [Paths.parse,Paths.input,List.count_replicate]
  conv at u => arg 2; rw [e]
  exact u

theorem finite (p : Table m) (q : Label m) (h : Nat) (w : Serial.Input) :
    (encoding p q h).left=Serial.west ∧ (encoding p q h).right=Serial.east ∧
    ((encoding p q h).data w).length≤10817+709278*clock q (h+1) := by
  refine ⟨rfl,rfl,?_⟩
  have z := Serial.size (fun u => program p (Paths.parse q u) (h+1)) (fun _ => mark .low) w
  simpa only [program,timing,Paths.parse] using z

theorem spatial (p : Table m) (s : State m) (h t : Nat) :
    detector.fires (run (board p s h) t) ↔ rings p s h t :=
  ((loaded p s h).spatial t).trans (criterion p s h t)

theorem vertical (p : Table m) (s : State m) (h t : Nat) :
    found (board p s h) t ↔ rings p s h t :=
  ((loaded p s h).vertical t).trans (criterion p s h t)

theorem bounded (p : Table m) (s : State m) (h : Nat) :
    detector.eventually (board p s h) ↔ stopped p (iterateSource (Two.step p) s h) := by
  rw [Paths.by_horizon]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨j,l,_,g⟩ := (spatial p s h t).mp e
    exact ⟨j,l,g⟩
  rintro ⟨j,l,e⟩
  exact ⟨date s.pc j,(spatial p s h _).mpr ⟨j,l,rfl,e⟩⟩

theorem beat (p : Table m) (s : State m) {h : Nat} (l : j≤h) :
    run (board p s h) (Home.mark (clock s.pc (j+1))) sensor=false ↔
      stopped p (iterateSource (Two.step p) s j) := by
  have z : clock s.pc (j+1)≤(program p s (h+1)).length := by
    rw [program,timing]
    exact ordered _ (by omega)
  rw [(loaded p s h).pulse z,snapshot p s (by omega),before,←actual_bell,←marked]
  simp

end Rule30.ForwardLoom.Bobbin.Relay.Counter
