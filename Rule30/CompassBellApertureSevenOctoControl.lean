import Rule30.CompassBellApertureSevenOctoSource

/-!
One selector suffices for any predicate of the three inputs or of
the three generated instruction choices. All decisions occur at the
same physical tick, followed by indefinite silence on a negative.
-/
namespace Rule30.Watched.Control.Seven.Edge.Octo

def encode (a b c d e f g h : Bool) : Gate :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat)%256,
    Nat.mod_lt _ (by decide)⟩

def compile (p : State → Bool) :=
  encode (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem allMaps (p : State → Bool) (s : State) : eval (compile p) s=p s := by
  have v : ∀ a b c d e f g h : Bool,let j:=encode a b c d e f g h
      eval j 0=a ∧ eval j 1=b ∧ eval j 2=c ∧ eval j 3=d ∧
      eval j 4=e ∧ eval j 5=f ∧ eval j 6=g ∧ eval j 7=h := by decide +kernel
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩ := v (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
  have h : ∀ i : State,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +kernel
  rcases h s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7

def choiceAt (v : Bool) : Fin Anchor.table.program.size :=
  ScanHead.address 129 (Scan.binary v false)

theorem options (v : Bool) :
    (choiceAt v).val=201+15*v.toNat ∧ (Anchor.table.program.rules (choiceAt v)).length=3384+846*v.toNat := by
  cases v <;> decide +kernel

def Joint (N : Nat) (g : Gate) (a b c y : Bool) :=
  let z := index a b c
  let r := (install N g).row [a,b,c]
  let w := source N g z
  Result r y (time N+40) ∧
    (Anchor.reports w ↔ y=true) ∧ (y=false → Anchor.alive w) ∧
    (∀ n,6≤n → n≤N → ∀ k,run r (time n) (position (N-n) k)=signal z k) ∧
    Executed N g z

theorem joint (p : State → Bool) (N : Nat) (u : 6≤N) (a b c : Bool) :
    Joint N (compile p) a b c (p (index a b c)) := by
  unfold Joint
  rw [wired,←allMaps p (index a b c)]
  exact ⟨ordinary u _ _,(active u _ _).1,(active u _ _).2,
    fun _ h v k => recurrent h v _ _ k,generated u _ _⟩

theorem every (p : Bool → Bool → Bool → Bool) :
    ∃ g : Gate,∀ N≥6,∀ a b c,Joint N g a b c (p a b c) := by
  let q (s : State) := p (s.val.testBit 0) (s.val.testBit 1) (s.val.testBit 2)
  refine ⟨compile q,?_⟩
  intro N u a b c
  have v : q (index a b c)=p a b c := by cases a <;> cases b <;> cases c <;> rfl
  rw [←v]
  exact joint q N u a b c

theorem generatedChoice (p : Bool → Bool → Bool → Bool) :
    ∃ g : Gate,∀ N≥6,∀ a b c,
      let z := index a b c
      Joint N g a b c (p (signal z 0) (signal z 1) (signal z 2)) :=
  ⟨_,joint (fun z => p (signal z 0) (signal z 1) (signal z 2))⟩

end Rule30.Watched.Control.Seven.Edge.Octo
