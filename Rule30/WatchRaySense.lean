import Rule30.WatchRayHead

/-!
Take either component of the effective symbol. An optional inverting
step makes the combined scan and load duration even. The resulting
register is available to an arbitrary program of two-bit operations.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail

def pick (b : Bool) : Program := if b then [.pulse true] else []
def extra (n : Nat) (b : Bool) := decide ((n+b.toNat)%2=1)
def pad (u : Bool) : Program := if u then [.push 1 0,.pulse true] else []
def sense (n : Nat) (b : Bool) := pick b ++ pad (extra n b)
def catchBit (n : Nat) (b : Bool) := sense n b ++ loader 6
def unit (n : Nat) (b : Bool) (fs : List Duet.Map) := catchBit n b ++ Duet.text fs

def extract (b : Bool) (u : Bool × Bool) := if b then !u.2 else u.1
def input (n : Nat) (b : Bool) (x : Nat) :=
  position (extra n b ^^ extract b (letter x))

theorem sense_size (n : Nat) (b : Bool) :
    width (sense n b)=(extra n b).toNat ∧
    time (sense n b)=b.toNat+(extra n b).toNat := by
  unfold sense
  cases extra n b <;> cases b <;> decide

theorem size (n : Nat) (b : Bool) (fs : List Duet.Map) :
    width (unit n b fs)=(extra n b).toNat+97+Duet.travel fs ∧
    time (unit n b fs)=b.toNat+(extra n b).toNat+180+Duet.duration fs ∧
    (n+time (unit n b fs))%2=0 := by
  have u := (Duet.lengths fs).2.2.2
  unfold unit catchBit
  simp only [(plus _ _).1,(plus _ _).2,loader_size.1,loader_size.2,(sense_size n b).1,
    (sense_size n b).2]
  refine ⟨rfl,rfl,?_⟩
  change (n+(b.toNat+(extra n b).toNat+180+Duet.duration fs))%2=0
  unfold extra
  by_cases h : (n+b.toNat)%2=1 <;> simp only [h,decide_true,decide_false,
    Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem invert_bit (x : Nat) :
    (result (pad true) x).testBit 0=(!x.testBit 0) := by
  change (tick true (prepend 1 0 x)).testBit 0=_
  have a := bottom 1 0 x 0 (by decide)
  have f := congrArg (fun z => z.testBit 0) (trim 1 0 x)
  dsimp only at f
  rw [Nat.testBit_shiftRight] at f
  rw [tick_zero,a,show (prepend 1 0 x).testBit 1=x.testBit 0 from f]
  simp [localRule]

theorem sample (n x : Nat) (b : Bool) :
    legal (sense n b) x=true ∧
    (result (sense n b) x).testBit 0=(extra n b ^^ extract b (letter x)) := by
  unfold sense
  cases extra n b <;> cases b
  · rw [Bool.false_xor];exact ⟨rfl,rfl⟩
  · refine ⟨rfl,?_⟩
    change (tick true x).testBit 0=_
    rw [tick_zero]
    simp [localRule,extract,letter]
  · rw [Bool.true_xor];exact ⟨rfl,invert_bit x⟩
  · refine ⟨rfl,?_⟩
    change (result (pad true) (tick true x)).testBit 0=_
    rw [invert_bit]
    rw [tick_zero]
    simp [localRule,extract,letter]

theorem capture (n x : Nat) (b : Bool) :
    legal (catchBit n b) x=true ∧
    Duet.Holds (result (catchBit n b) x) (input n b x) := by
  obtain ⟨a,e⟩ := sample n x b
  obtain ⟨u,v⟩ := loaded (result (sense n b) x)
  obtain ⟨_,_,_,f,g⟩ := join (sense n b) (loader 6) (fun _ => false) x
  rw [catchBit,f,g,a,u]
  rw [e] at v
  exact ⟨rfl,v⟩

theorem process (n x : Nat) (b : Bool) (fs : List Duet.Map) :
    legal (unit n b fs) x=true ∧
    Duet.Holds (result (unit n b fs) x) (Duet.compute fs (input n b x)) := by
  obtain ⟨a,e⟩ := capture n x b
  obtain ⟨u,v⟩ := Duet.run_ok e fs
  obtain ⟨_,_,_,f,g⟩ := join (catchBit n b) (Duet.text fs) (fun _ => false) x
  rw [unit,f,g,a,u]
  exact ⟨rfl,v⟩

theorem choose {x y : Nat} (n : Nat) (e : letter x≠letter y) :
    ∃ b,input n b x≠input n b y := by
  have both : ∀ (a c : Bool) (i j : Bool × Bool),
      i≠j → position (a ^^ extract false i)≠position (a ^^ extract false j) ∨
      position (c ^^ extract true i)≠position (c ^^ extract true j) := by
    rintro a c ⟨f,g⟩ ⟨j,k⟩
    revert a c f g j k
    decide
  rcases both (extra n false) (extra n true) _ _ e with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

end Rule30.Watched.Control.Motion.Vault.Ray
