import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadPhysical

/-! On every visit to 10 the next instruction reads a computed bit.
It can grow, preserve or shrink the then current data width. -/
namespace Rule30.WriteChain.Strip.Head

def signal (v : Word) := atBit v 2 || !(atBit v 3 || atBit v 4)

def Feedback (v : Word) :=
  let z := rewrite v
  instruction v=(2,0) ∧ atBit z 0=false ∧ atBit z 1=false ∧
    atBit z 2=signal v ∧
    if signal v then instruction z=(3,1) ∧ (rewrite z).length=z.length+1 else
    if atBit v 3 then instruction z=(2,1) ∧ (rewrite z).length=z.length else
    (rewrite z).length<z.length

theorem outcomes (v : Word) :
    instruction (true::v)=(2,0) ∧
    instruction (false::false::true::v)=(3,1) ∧
    instruction (false::false::false::false::v)=(2,1) ∧
    instruction (false::false::false::true::true::true::v)=(3,2) ∧
    instruction (false::false::false::true::false::false::true::v)=(3,3) ∧
    instruction (false::false::false::true::false::false::false::false::v)=(4,3) ∧
    instruction (false::false::false::true::false::false::false::true::v)=(4,4) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem shorter {w : Word} (h : Pair (pack w) false false)
    (a : atBit (pack w) 4=false) (b : atBit (pack w) 5=true) :
    (rewrite w).length<w.length := by
  have g := width w
  rw [instruction,code,Test,h.2.1,h.2.2,a,b] at g
  cases e : select (pack w) <;> rw [e] at g <;> simp [extra] at g <;> omega

theorem handoff {v : Word} (h : Pair (pack v) true false) : Feedback v := by
  have c : instruction v=(2,0) := by rw [instruction,code,Test,h.2.1];rfl
  have e := step v
  rw [c] at e
  change tick (tick (pack v))=_ at e
  have a := h.yx
  obtain ⟨p,q⟩ := h.written
  rw [e] at a p q
  refine ⟨c,a.2.1,a.2.2,p,?_⟩
  have g := width (rewrite v)
  cases s : signal v with
  | true =>
    have u : atBit (pack (rewrite v)) 4=true := p.trans s
    have t : instruction (rewrite v)=(3,1) := by
      rw [instruction,code,Test,a.2.1,a.2.2,u]
      rfl
    rw [t] at g
    exact ⟨t,by dsimp only at g;omega⟩
  | false =>
    have u : atBit (pack (rewrite v)) 4=false := p.trans s
    have l : atBit (pack (rewrite v)) 5=(!atBit v 3) := q s
    cases f : atBit v 3 <;> rw [f] at l
    · exact shorter a u l
    have t : instruction (rewrite v)=(2,1) := by
      rw [instruction,code,Test,a.2.1,a.2.2,u,l]
      rfl
    rw [t] at g
    exact ⟨t,by dsimp only at g;omega⟩

theorem independent (e f g : Bool) (v : Word) :
    let w := true::false::e::f::g::v
    signal w=(e || !(f || g)) ∧ Feedback w :=
  ⟨rfl,handoff ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem forever (m : Nat) (b : Bool) (v : Word) (k : Nat) :
    ∃j,k≤j ∧ k<(tape (boot m b v) j).length ∧ Feedback (tape (boot m b v) j) ∧
      invert (tape (boot m b v) (j+2)) (j+2)=boot m b v := by
  obtain ⟨n,g⟩ := growing m b v k
  obtain ⟨j,h,p⟩ := recurring m b v (k+n)
  exact ⟨j,by omega,g j (by omega),handoff p,back _ _⟩

end Rule30.WriteChain.Strip.Head
