import Rule30.Plan.Pass

/-!
A four-phase marked cyclic tag system. On inputs (1000)^n it passes
through (01)^n and then (1000)^(n/2). An odd number of pairs leaves
the next phase at instruction 2. If a block remains it starts with a 1
and so visits the mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half
open CTS (Program initial next)

def program : Program where
  size := 4
  positive := by decide
  rules i := match i.val with
    | 0 => [false,true]
    | 3 => [true,false,false,false]
    | _ => []

def target : Plan.Target where
  prog := program
  mark := ⟨2,by decide⟩
  width := 4
  expands := by decide
  fits := by decide

def tape : Nat → List Bool
  | 0 => []
  | n+1 => true::false::false::false::tape n

def pairs : Nat → List Bool
  | 0 => []
  | n+1 => false::true::pairs n

theorem join (m n : Nat) : tape (m+n)=tape m++tape n := by
  induction m with
  | zero => simp [tape]
  | succ m ih => rw [Nat.succ_add,tape,ih,tape];rfl

def hit (i : Fin 4) (w : List Bool) := Halts next target.marked ⟨i,w⟩

theorem blank (i : Fin 4) : ¬hit i [] := by
  rintro ⟨n,a⟩
  have h : iterateSource next (⟨i,[]⟩ : CTS.Config program) n=⟨i,[]⟩ := by
    clear a
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  change target.marked (iterateSource next (⟨i,[]⟩ : CTS.Config program) n) at a
  rw [h] at a
  exact nomatch a.2

private theorem pass {i : Fin 4} {b : Bool} (h : i.val≠2 ∨ b=false) (w : List Bool) :
    hit i (b::w) ↔ hit (i+1) (if b then w++program.rules i else w) := by
  constructor
  · rintro ⟨_|n,a⟩
    · have hx : i.val=2 := congrArg Fin.val a.1
      have hb : b=true := Option.some.inj a.2
      simp [hx,hb] at h
    exact ⟨n,a⟩
  rintro ⟨n,a⟩
  exact ⟨n+1,a⟩

private theorem a0 (w : List Bool) : hit 0 (true::w) ↔ hit 1 (w++[false,true]) :=
  pass (i:=0) (b:=true) (by decide) w
private theorem a1 (w : List Bool) : hit 1 (false::w) ↔ hit 2 w :=
  pass (i:=1) (b:=false) (by decide) w
private theorem a2 (w : List Bool) : hit 2 (false::w) ↔ hit 3 w :=
  pass (i:=2) (b:=false) (by decide) w
private theorem a3 (w : List Bool) : hit 3 (false::w) ↔ hit 0 w :=
  pass (i:=3) (b:=false) (by decide) w
private theorem b0 (w : List Bool) : hit 0 (false::w) ↔ hit 1 w :=
  pass (i:=0) (b:=false) (by decide) w
private theorem b1 (w : List Bool) : hit 1 (true::w) ↔ hit 2 w := by
  simpa [program] using pass (i:=1) (b:=true) (by decide) w
private theorem b3 (w : List Bool) :
    hit 3 (true::w) ↔ hit 0 (w++[true,false,false,false]) :=
  pass (i:=3) (b:=true) (by decide) w

theorem first (n : Nat) (v : List Bool) : hit 0 (tape n++v) ↔ hit 0 (v++pairs n) := by
  induction n generalizing v with
  | zero => simp [tape,pairs]
  | succ n ih =>
    simp only [tape,List.cons_append,List.append_assoc,a0,a1,a2,a3]
    rw [ih,List.append_assoc]
    rfl

theorem second (n : Nat) (v : List Bool) : hit 0 (pairs (2*n)++v) ↔ hit 0 (v++tape n) := by
  induction n generalizing v with
  | zero => simp [tape,pairs]
  | succ n ih =>
    simp only [Nat.mul_succ,pairs,List.cons_append,List.append_assoc,b0,b1,a2,b3]
    rw [ih,List.append_assoc]
    rfl

private theorem convertPairs (n : Nat) : hit 0 (tape n) ↔ hit 0 (pairs n) := by
  simpa using first n []

theorem even (n : Nat) : hit 0 (tape (2*n)) ↔ hit 0 (tape n) := by
  rw [convertPairs]
  simpa using second n []

private theorem extra (n : Nat) : pairs (n+1)=pairs n++[false,true] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w => false::true::w) ih

theorem odd (n : Nat) : hit 0 (tape (2*n+1)) ↔ 0<n := by
  rw [convertPairs,extra,second]
  change hit 0 (false::true::tape n) ↔ _
  rw [b0,b1]
  cases n with
  | zero => simp [tape,blank]
  | succ n => exact ⟨fun _ => Nat.succ_pos _, fun _ => ⟨0,rfl,rfl⟩⟩

def power (n : Nat) := ∃ k : Nat, n=2^k

theorem doubled (n : Nat) : power (2*n) ↔ power n := by
  constructor
  · rintro ⟨_|k,h⟩
    · rw [Nat.pow_zero] at h;omega
    rw [Nat.pow_succ] at h
    exact ⟨k,by omega⟩
  rintro ⟨k,rfl⟩
  exact ⟨k+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩

theorem source (n : Nat) :
    Halts next target.marked (initial program (tape n)) ↔ 0<n ∧ ¬power n := by
  change hit 0 (tape n) ↔ _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · simp [z,tape,blank]
    rcases show n=2*(n/2) ∨ n=2*(n/2)+1 by omega with e|e
    · have h := ih (n/2) (by omega)
      rw [e,even,h,doubled]
      rw [and_iff_right (by omega),and_iff_right (by omega)]
    rw [e,odd]
    constructor
    · intro g
      refine ⟨by omega,?_⟩
      rintro ⟨_|k,h⟩
      · rw [Nat.pow_zero] at h;omega
      rw [Nat.pow_succ] at h;omega
    exact fun h => by
      apply Classical.byContradiction
      intro a
      exact h.2 ⟨0,by rw [Nat.pow_zero];omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Half
