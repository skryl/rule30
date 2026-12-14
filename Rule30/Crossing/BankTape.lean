import Rule30.Crossing.BankGround

/-!
The finite initialized tape is followed by a returning instruction.
Inverting a command reads the remaining tape at initialization. It
never needs to know the sender or receiver bits.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def tail : Op := ⟨14,21,0x13c873,0⟩
def waiting (x : Row) (s : Pair) := Same x ground 0 ∧ Switch.bank x s.1 s.2
def roll (s : Pair) : Pair := (true,s.1 && !s.2)
def shift (x : Row) (n : Nat) := atSite (front x (14*n)) (-21*n)
def idle (s : Pair) : Nat → Pair
  | 0 => s
  | k+1 => roll (idle s k)

private theorem posted : tail.Present ground := by
  have p : Has ground (-21) 21 (dock >>> 121) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_neg (by omega),
      show (-21+(i:Int)+142).toNat=121+i by omega]
  exact p.replace (by decide) (by decide +kernel)

private theorem guardTail : Protected tail :=
  protects (bs:=[true,true,false,true,true,false]) (by decide) (by decide +kernel)

private theorem walk {x : Row} {u v : Bool} (cmd : tail.Present x)
    (h : Switch.bank x u v) :
    Switch.bank (tail.turn x) true (u && !v) := by
  rw [Connect.turn_eq]
  cases u <;> cases v
  · exact moved cmd h (bs:=[true,false,false,true,true,true]) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=[true,false,false,true,true,true]) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=[true,false,true,false,true,true]) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=[true,false,false,true,true,true]) (by decide) (by decide +kernel)

theorem waiting.step {x : Row} {s : Pair} (h : waiting x s) :
    waiting (tail.turn x) (roll s) := by
  have p := Op.Present.other posted (y:=x) h.1
  refine ⟨fun i hi => (guardTail p h.1 i hi).trans ?_,walk p h.2⟩
  rw [Connect.turn_eq,atSite]
  change front ground 14 (-21+i) = _
  rw [show -21+i=i-21 by omega]
  exact cycle i hi

theorem waiting.all {x : Row} {s : Pair} (h : waiting x s) (n : Nat) :
    waiting (shift x n) (idle s n) := by
  induction n with
  | zero =>
    have eq : shift x 0 = x := by funext i;simp [shift,atSite,front,run]
    rw [eq];exact h
  | succ n ih =>
    have eq : shift x (n+1) = tail.turn (shift x n) := by
      rw [shift,Connect.turn_eq,shift,Connect.local_eq,← combine]
      funext i
      rw [atSite,atSite,atSite]
      change front x (14*(n+1)) (-21*↑(n+1)+i) =
        front x (14*n+14) (-21*↑n+(-(21:Int)+i))
      rw [show 14*(n+1)=14*n+14 by omega]
      congr 1;omega
    rw [eq];exact ih.step

theorem oscillates (s : Pair) (k : Nat) :
    idle s (2*k+1) = roll s ∧ idle s (2*k+2) = roll (roll s) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have r : roll (roll (roll s)) = roll s := by
      obtain ⟨u,v⟩ := s;cases u <;> cases v <;> decide
    rw [show 2*(k+1)+1=(2*k+2)+1 by omega,show 2*(k+1)+2=(2*k+2)+2 by omega]
    exact ⟨by rw [idle,ih.2,r],by rw [idle,idle,ih.2,r]⟩

private theorem keep (o : Op) (y : Row) {n k : Nat} (le : k ≤ n) :
    Op.Pins (o.fill y n) (o.width+k) (o.fill y k) := by
  intro i lo hi
  induction n with
  | zero =>
    have z : k=0 := by omega
    subst k;rfl
  | succ n prev =>
    by_cases eq : n+1=k
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact prev (by omega)

theorem loaded {o : Op} (safe : Protected o) (y : Row) :
    o.Present (o.load y) ∧ Same (o.turn (o.load y)) y 0 := by
  have use (n : Nat) : Op.Pins (o.load y) (o.width+n) (o.fill y n) := by
    intro i lo hi
    by_cases e : n ≤ (-i).toNat
    · exact keep o y e _ lo hi
    exact (keep o y (n:=n) (k:=(-i).toNat) (by omega) i (by omega) hi).symm
  refine ⟨(advance safe (use 0)).1,?_⟩
  intro i hi
  exact (advance safe (use (-i).toNat)).2 _ (by omega) hi

def tape : List Pair → Row
  | [] => ground
  | p::ps => (command p.1 p.2).load (tape ps)

theorem supply {x : Row} {ps : List Pair} {a b : Bool}
    (h : Same x (tape ((a,b)::ps)) 0) :
    (command a b).Present x ∧ Same (Switch.block.turn x) (tape ps) 0 := by
  obtain ⟨p,q⟩ := loaded (safe a b) (tape ps)
  have cmd := Op.Present.other p (y:=x) h
  exact ⟨cmd,fun i hi => (safe a b cmd h i hi).trans (q i hi)⟩

theorem fixed (ps : List Pair) : Same (tape ps) ground (stop ps.length) := by
  induction ps with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have q := (supply (x:=tape ((a,b)::ps)) (a:=a) (b:=b) (ps:=ps) (fun _ _ => rfl)).2
    exact shield (fun i hi => (q i (by unfold stop at hi;omega)).trans (ih i hi))

def seed (u v : Bool) (ps : List Pair) : Row := fun i =>
  if i < 0 then tape ps i else (Switch.packet u v).testBit i.toNat

theorem fixed_tails (u v : Bool) (ps : List Pair) :
    (∀ i : Int, i < stop ps.length →
      seed u v ps (i-2961) = seed u v ps i ∧ seed u v ps i = ground i) ∧
    (∀ i : Int, 5 < i → seed u v ps i = false) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have h : i < -142 := by unfold stop at hi;omega
    rw [seed,seed,if_pos (by omega),if_pos (by omega),fixed ps i hi,
      fixed ps (i-2961) (by omega),periodic i h]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet u v < 2^6 by cases u <;> cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.PhaseReader.Memory.Route.Banks
