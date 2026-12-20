import Rule30.BobbinRelayCounterCompactStage

/-! Exact all-tick release semantics after table specialization. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
open Two
open Two.Paths (Atom history)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
set_option Elab.async false

variable {m k j n : Nat}

def encoding (p : Table m) (q : Label m) (h : Nat) :=
  Serial.encode (fun w => program p (Paths.parse q w) (h+1)) (fun _ => mark .low)
def board (p : Table m) (s : State m) (h : Nat) :=
  (encoding p s.pc h).row (Paths.input s.x s.y)
def date (p : Table m) (q : Label m) (j : Nat) := anchor (clock p q (j+1))
def rings (p : Table m) (s : State m) (h t : Nat) :=
  ∃j,j≤h ∧ t=date p s.pc j ∧ stopped p (iterateSource (Two.step p) s j)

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
    ((encoding p q h).data w).length≤10817+709278*clock p q (h+1) := by
  refine ⟨rfl,rfl,?_⟩
  have z := Serial.size (fun u => program p (Paths.parse q u) (h+1)) (fun _ => mark .low) w
  simpa only [program,timing,Paths.parse] using z

theorem spare (p : Table m) (q : Label m) (v : Atom m → Bool) (l : j≤n) :
    ∃c,stages p q v n=stages p q v j++c := by
  induction l with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨c,e⟩ := ih
    exact ⟨c++_,by rw [stages,e,List.append_assoc]⟩

theorem criterion (p : Table m) (s : State m) (n k : Nat) :
    (k≤(program p s n).length ∧ Serial.value (program p s n) (mark .low) k=4) ↔
      ∃j,j<n ∧ k=clock p s.pc (j+1) ∧ stopped p (iterateSource (Two.step p) s j) := by
  constructor
  · rintro ⟨a,e⟩
    rw [program,timing] at a
    induction n with
    | zero =>
      have u : k=0 := Nat.eq_zero_of_le_zero a
      subst k
      exact False.elim ((by decide : mark .low≠4) e)
    | succ n ih =>
      by_cases l : k≤clock p s.pc n
      · rw [program,stages,atLeft (by rwa [timing])] at e
        obtain ⟨i,r,u,w⟩ := ih l e
        exact ⟨i,by omega,u,w⟩
      by_cases h : k=clock p s.pc (n+1)
      · rw [h,program,←timing p s.pc (readout p s) (n+1),complete,done,marked,before,
          actual_bell] at e
        exact ⟨n,by omega,h,e⟩
      have c := elapsed p s.pc (readout p s) n
      rw [program,stages,atRight (by rw [timing];omega),timing,done,stage,
        atLeft (by omega)] at e
      exact False.elim (working _ _ _ _ _ _ (by omega) e)
  rintro ⟨j,l,rfl,e⟩
  obtain ⟨c,u⟩ := spare p s.pc (readout p s) l
  rw [program,u,←timing p s.pc (readout p s) (j+1),atLeft (Nat.le_refl _),complete,done,
    marked,before,actual_bell,List.length_append]
  exact ⟨Nat.le_add_right _ _,e⟩

theorem exactTimes (p : Table m) (s : State m) (h t : Nat) :
    (detector.fires (run (board p s h) t) ↔ rings p s h t) ∧
    (found (board p s h) t ↔ rings p s h t) := by
  have u := loaded p s h
  rw [u.spatial,u.vertical,and_self]
  constructor
  · rintro ⟨k,g,rfl,e⟩
    obtain ⟨j,l,rfl,a⟩ := (criterion p s (h+1) k).mp ⟨g,e⟩
    exact ⟨j,by omega,rfl,a⟩
  rintro ⟨j,l,rfl,e⟩
  obtain ⟨a,b⟩ := (criterion p s (h+1) (clock p s.pc (j+1))).mpr ⟨j,by omega,rfl,e⟩
  exact ⟨_,a,rfl,b⟩

theorem agrees (p : Table m) (s : State m) (h : Nat) :
    (exhausted p s h ↔ detector.eventually (board p s h)) ∧
    (exhausted p s h ↔ ∃t,found (board p s h) t) := by
  have a : exhausted p s h ↔ stopped p (iterateSource (Two.step p) s h) :=
    Fifo.Return.Stack.bounded p s h
  have b : exhausted p s h ↔ detector.eventually (board p s h) := by
    rw [a,Paths.by_horizon]
    constructor
    · rintro ⟨j,l,e⟩
      exact ⟨_,(exactTimes p s h _).1.mpr ⟨j,l,rfl,e⟩⟩
    rintro ⟨t,e⟩
    obtain ⟨j,l,_,g⟩ := (exactTimes p s h t).1.mp e
    exact ⟨j,l,g⟩
  exact ⟨b,b.trans (exists_congr (fun t =>
    (exactTimes p s h t).1.trans (exactTimes p s h t).2.symm))⟩

end Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
