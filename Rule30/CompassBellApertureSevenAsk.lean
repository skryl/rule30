import Rule30.CompassBellApertureSevenAskStation

/-!
The command records are read by the evolving eastern word.
An arbitrary number of failed queries can precede either
outcome. A silent input continues to generate live one heads.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask
open Well (scanner)

theorem requests (w : List Bool) :
    Halts CTS.next (scanner machine).Mark (source w) ↔
      detector.eventually (code.row w) := by
  obtain ⟨h,j,_,_,_,_,p,q⟩ := station w
  constructor
  · rintro ⟨i,y⟩
    obtain ⟨n,u,z⟩ := (p i).mp y
    exact ⟨_,(stationary _ _).mpr ⟨n,rfl,z⟩⟩
  rintro ⟨t,y⟩
  obtain ⟨n,u,z⟩ := (q t).mp y
  exact ⟨_,z⟩

theorem live (w : List Bool) :
    ¬Halts CTS.next CTS.halted (source w) := by
  obtain ⟨h,j,_,_,p,g,_⟩ := station w
  have u (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => exact Nat.lt_of_le_of_lt (Nat.le_trans ih (Nat.le_add_right _ _)) (g n)
  have a (n : Nat) (x : Well.Config machine) :
      iterateSource CTS.next x (n+1)=CTS.next (iterateSource CTS.next x n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (CTS.next x)
  rintro ⟨n,z⟩
  have d (k : Nat) : (trace w (n+k)).tape=[] := by
    induction k with
    | zero => exact z
    | succ k ih =>
      rw [←Nat.add_assoc]
      unfold trace at ih ⊢
      rw [a,CTS.next,ih]
      exact ih
  have q := d (j n-n)
  rw [Nat.add_sub_of_le (u n)] at q
  have e : (trace w (j n)).tape.head?=some true := (p n).2.2.1.2.2.2.1.2.1
  rw [q] at e
  contradiction

abbrev goal := (scanner machine).target
def bits (w : List Bool) := Quay.tape machine (track w.tail) (seed (head w))

theorem exhaustion (w : List Bool) :
    Halts CTS.next CTS.halted (Drain.initial goal (bits w)) ↔
      detector.eventually (code.row w) :=
  (Drain.exhaustion goal (bits w)).symm.trans (requests w)

theorem silence (m n : Nat) :
    let w := false::(List.replicate m true++List.replicate n false++[true])
    Halts CTS.next (scanner machine).Mark (source w) ↔ n%2=1 := by
  dsimp only
  rw [requests,encoded]
  constructor
  · rintro ⟨t,d⟩
    exact ((delayed m n t).mp d).1
  intro h
  exact ⟨_,(delayed m n _).mpr ⟨h,rfl⟩⟩

theorem nonmonotone :
    let hit := fun xs => detector.eventually (code.row (false::xs))
    ¬hit [false,false,true] ∧ hit [true,false,true] ∧ ¬hit [true,true,true] := by
  have f (m n : Nat) : detector.eventually
      (code.row (false::(List.replicate m true++List.replicate n false++[true]))) ↔ n%2=1 :=
    (requests _).symm.trans (silence m n)
  exact ⟨fun h => (show ¬2%2=1 by decide) ((f 0 2).mp h),
    (f 1 1).mpr rfl,fun h => (show ¬0%2=1 by decide) ((f 2 0).mp h)⟩

def last (b : Bool) (n : Nat) := b::(List.replicate n false++[true])

theorem finalTest (b : Bool) (n t : Nat) :
    detector.fires (run (code.row (last b n)) t) ↔
      t=45*n+13 ∧ (if b then n%2=0 else n%2=1) := by
  rw [stationary]
  change (∃ i,t=45*i+13 ∧ report b (List.replicate n false++[true]) i=true) ↔ _
  constructor
  · rintro ⟨i,e,r⟩
    obtain ⟨rfl,v⟩ := (zeros _ _ _).mp r
    exact ⟨e,v⟩
  rintro ⟨e,v⟩
  exact ⟨n,e,(zeros _ _ _).mpr ⟨rfl,v⟩⟩

theorem opposite (n : Nat) :
    code.row (last true n)=flip (code.row (last false n)) 1 ∧
    (Halts CTS.next (scanner machine).Mark (source (last true n)) ↔
      ¬Halts CTS.next (scanner machine).Mark (source (last false n))) := by
  have h (b : Bool) : Halts CTS.next (scanner machine).Mark (source (last b n)) ↔
      (if b then n%2=0 else n%2=1) := by
    rw [requests]
    constructor
    · rintro ⟨t,v⟩
      exact ((finalTest _ _ _).mp v).2
    exact fun e => ⟨_,(finalTest _ _ _).mpr ⟨rfl,e⟩⟩
  exact ⟨one _,by rw [h,h];simp;omega⟩

end Rule30.Watched.Control.Seven.Edge.Ask
