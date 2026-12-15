import Rule30.TwoExpandSpeed

/-! One Rule 30 excursion at the exact date of any selected
expanding update. The gain and initial magnitude are parameters
of the installation, independent of the transported bit. -/
namespace Rule30.Two.Expand.Road
open Motion ReturnMemory Reflect
open Echo (Speed)
variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k n : Nat}

def routeTape (v : Speed) (n : Nat) (y : Tape) :=
  route (load (start v) (repeatTape v n y)) (78*(n+1)) 0

def Flight (x : Row) (v : Speed) (n : Nat) (y : Tape) (b : Bool) :=
  Travel x 0 (!b) (load (start v) (repeatTape v n y)) (78*(n+1)) 0

def seed (v : Speed) (n : Nat) (y : Tape) (b : Bool) : Row := fun i =>
  if i≤0 then routeTape v n y (-i).toNat
  else if i≤13 then RightMemory.payload (!b) i else false

variable {v : Speed}

theorem launch (v : Speed) (n : Nat) (y : Tape) (b : Bool) :
    Flight (seed v n y b) v n y b := by
  constructor
  · intro i
    simp only [seed,routeTape,if_pos (by omega : (0:Int)-i≤0)]
    congr 1;omega
  apply ReturnMemory.start
  intro i l h
  simp [seed,if_neg (by omega : ¬i≤0),h]

theorem bit (v : Speed) (n : Nat) (y : Tape) (b : Bool) : seed v n y b 3=b := by
  cases b <;> rfl

theorem one (v : Speed) (n : Nat) (y : Tape) (j : Int) (e : j≠3) :
    seed v n y true j=seed v n y false j := by
  simp only [seed]
  split
  · rfl
  rename_i h
  split
  · have a := RightMemory.one_cell j e
    rw [RightMemory.seed,RightMemory.seed,if_neg h,if_neg h] at a
    exact a.symm
  rfl

def duration (v : Speed) (n : Nat) := (780+period v)*(n+1)

theorem Flight.out (h : Flight x v n y b) (i : Nat) (l : i<78*(n+1)) :
    Rule30.run x (10*i+2) (i+1)=(!b) := by
  simpa using Travel.sample h i l

theorem afterTurn {t : Nat}
    (e : Live (Rule30.run x t) j b (load (start v) y)) :
    Live (Rule30.run x (t+time (start v))) (j-70) b y := by
  have r := execute (p:=start v) e
  obtain ⟨_,_,_,_,d,f⟩ := block v b
  rwa [←run_add,d,f,show j+ -70=j-70 by omega] at r

theorem Flight.first (h : Flight x v n y b) :
    Live (Rule30.run x (780*(n+1)+period v)) (78*n) b (repeatTape v n y) := by
  obtain ⟨p,g⟩ := Travel.returning h
  have a := (block v b).2.2.2.1
  rw [show 780*(n+1)+period v=10*(78*(n+1))+20+time (start v) by omega,
    show (78:Int)*n=0+↑(78*(n+1):Nat)-8-70 by omega]
  apply afterTurn
  rw [Bool.not_not] at g
  rw [arriving] at p
  exact ⟨p,g⟩

theorem Flight.inbound (h : Flight x v n y b) (i : Nat) (l : i≤n) :
    Rule30.run x (780*(n+1)+period v*(i+1)) (78*((n:Int)-i)+1)=b := by
  have a := sample h.first i l
  rwa [←run_add,Nat.add_assoc,Nat.add_comm (period v) (period v*i),←Nat.mul_succ,show (78:Int)*n-78*i=78*((n:Int)-i) by omega] at a

theorem Flight.arrive (h : Flight x v n y b) :
    Live (Rule30.run x (duration v n)) 0 b y := by
  have a := move h.first
  rwa [←run_add,show (78:Int)*n-78*n=0 by omega,
    show 780*(n+1)+period v+period v*n=duration v n by
      rw [duration,Nat.add_mul,Nat.mul_succ (period v)];omega] at a

theorem update {Q : Type} {a : Q → Order Q} {s : State Q} (d : ¬done a s)
    (e : s.2=n+1) (h : Flight x (Echo.speed (a s.1) (4*s.2)) n y b) :
    Live (Rule30.run x (702*(tick a s).2)) 0 b y := by
  have p := h.arrive
  have r := (Echo.run d).2
  unfold Echo.back at r
  have f : duration (Echo.speed (a s.1) (4*s.2)) n=702*(tick a s).2 := by
    have u : s.2%3=0 ∨ Echo.speed (a s.1) (4*s.2)≠.middle := by
      have m : (4*s.2%24)/4%3=s.2%3 := by omega
      by_cases k : s.2%3=0
      · exact Or.inl k
      right
      cases a s.1 <;> simp [Echo.speed,m,k] <;> split <;> decide
    cases t : Echo.speed (a s.1) (4*s.2) <;>
      rw [t] at r u <;> simp [Echo.span,duration,period] at * <;> omega
  rwa [f] at p

end Rule30.Two.Expand.Road
