import Rule30.CompassBellCrestLoomParse

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def project (h : Nat) (q : List Word) : Nat → Nat → Nat → Letters
  | 0,_,_ => []
  | r+1,j,n => q.flatMap (fun w => cell (r+1) (read h j w))++wait n++
      project h q r (j+1) (2*n)

def raw (w : Word) := wait (height w)++project (height w) (parse w) (height w) 0 1

def shr : Nat → Nat → Nat
  | 0,m => m
  | j+1,m => shr j m/2

def lower (j : Nat) (p : Nat×Nat) := (shr j p.1,shr j p.2)

theorem shrRead (j m : Nat) : decide (shr j m%2=1)=m.testBit j := by
  induction j generalizing m with
  | zero => exact (Nat.testBit_zero _).symm
  | succ j ih =>
    have p : ∀i,shr i (m/2)=shr (i+1) m := by
      intro i
      induction i with
      | zero => rfl
      | succ i g => rw [shr,g];rfl
    rw [Nat.testBit_succ,←p,ih]

theorem projected (h r j n : Nat) (e : j+r≤h) (xs : Data) :
    project h (xs.map (pair h)) r j n=trace r (xs.map (lower j)) n := by
  induction r generalizing j n with
  | zero => rfl
  | succ r ih =>
    have a (p : Nat×Nat) : read h j (pair h p)=digit (lower j p) := by
      rw [readPair (by omega),digit,high,lower];simp only [shrRead]
    rw [project,trace,batch,List.flatMap_map,List.flatMap_map,
      ih _ _ (by omega),down,List.map_map]
    simp only [a]
    rfl

theorem rawLayout (h : Nat) (xs : Data) : raw (seed h xs)=plan h xs := by
  rw [raw,depthSeed,parsed,projected _ _ _ _ (by omega),plan,
    show xs.map (lower 0)=xs by exact List.map_id _]

def script (w : Word) := if parse w=[] then [] else raw w

theorem layout (h : Nat) {xs : Data} (e : xs≠[]) : script (seed h xs)=plan h xs := by
  rw [script,parsed,rawLayout,if_neg (by simp [e])]

theorem empty (h : Nat) : script (seed h [])=[] := by rw [script,parsed];rfl

theorem emptyFlat (h n : Nat) : Flat (trace h [] n) := by
  induction h generalizing n with
  | zero => exact fun _ l => by contradiction
  | succ h ih =>
    rw [trace,show batch (h+1) []=[] from rfl,List.nil_append]
    exact (idleFlat _).join (ih _)

theorem scriptResult (h : Nat) (xs : Data) : Result (seed h xs) (script (seed h xs)) := by
  by_cases e : xs=[]
  · subst xs
    rw [empty]
    rcases source h [] with ⟨_,g⟩|⟨k,b,⟨u,v,c,_,_⟩,_⟩
    · exact .inl ⟨fun _ l => by contradiction,g⟩
    have z : Flat (plan h []) := (idleFlat _).join (emptyFlat h 1)
    rw [c] at z
    have a := z (b,!b) (by simp)
    cases b <;> contradiction
  rw [layout h e]
  exact source h xs

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
