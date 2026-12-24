import Rule30.BobbinLogicTailPrimeEpochSwitchStripHeadRun
import Rule30.BobbinLogicTailPrimeEpochSwitchStripConnected

/-! One launch enters the seven-transition machine in four ticks and
executes it forever, with unbounded tape and recurrent 10 tests. -/
namespace Rule30.WriteChain.Strip.Head
open Launch (input receiver runFour fixed stamped)

def counter (n : Nat) (b : Bool) (v : Word) := (stock n b v).drop 2

def boot (m : Nat) (b : Bool) (v : Word) := counter (3*m+1) b (receiver b v)

theorem counter_format (n : Nat) (b : Bool) (v : Word) :
    pack (counter n b v)=stock n b v := by rfl

theorem test (n : Nat) (b : Bool) (v : Word) :
    atBit (counter n b v) 0=true ↔ n=0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n =>
    have h := (positive n b v).2.1
    rw [←counter_format] at h
    change atBit (counter (n+1) b v) 0=false at h
    rw [h]
    simp

theorem decrease (n : Nat) (b : Bool) (v : Word) :
    rewrite (counter (n+1) b v)=counter n b (grow b v) := by
  have e := positive n b v
  have h : instruction (counter (n+1) b v)=(2,1) := by
    rw [instruction,counter_format,code,Test,e.2.1,e.2.2,stock,Nat.mul_succ]
    rfl
  have p := step (counter (n+1) b v)
  rw [h,counter_format] at p
  change evolve (stock (n+1) b v) 2=_ at p
  rw [decrement] at p
  exact congrArg (List.drop 2) p.symm

theorem installed (m : Nat) (b : Bool) (v : Word) (j : Nat) :
    let w := boot m b v
    let s := 4+elapsed w j
    let i := 5+passed w j
    let z := pack (tape w j)
    evolve (input m b v) s=z ∧ place (input m b v) s=i ∧
      Paint (Rule30.run (seed (input m b v)) s) i z := by
  have g : evolve (input m b v) 4=pack (boot m b v) := by rw [runFour,boot,counter_format]
  have e : evolve (input m b v) (4+elapsed (boot m b v) j)=pack (tape (boot m b v) j) := by
    rw [add,g,run]
  have p : place (input m b v) (4+elapsed (boot m b v) j)=5+passed (boot m b v) j := by
    have a := Strip.width (input m b v) (4+elapsed (boot m b v) j)
    have k := Strip.width (input m b v) 4
    have c := ledger (boot m b v) j
    rw [e] at a
    rw [g,fixed] at k
    simp only [pack,List.length_cons] at a k
    omega
  exact ⟨e,p,by rw [←e,←p];exact running _ _⟩

theorem growing (m : Nat) (b : Bool) (v : Word) (k : Nat) :
    ∃n,∀j,n≤j → k<(tape (boot m b v) j).length := by
  obtain ⟨n,g⟩ := (stamped m b v).growing (k+2)
  refine ⟨n,fun j l => ?_⟩
  have h := bounds (boot m b v) j
  have e := g (4+elapsed (boot m b v) j) (by omega)
  rw [(installed m b v j).1] at e
  simp only [pack,List.length_cons] at e
  omega

theorem recurring (m : Nat) (b : Bool) (v : Word) (k : Nat) :
    ∃j,k≤j ∧ Pair (pack (tape (boot m b v) j)) true false := by
  let w := boot m b v
  obtain ⟨t,l,h⟩ := (stamped m b v).recurring (4+4*k)
  have p : evolve (input m b v) 4=pack w := by rw [runFour];exact (counter_format _ _ _).symm
  rw [show t=4+(t-4) by omega,add,p] at h
  obtain ⟨j,e⟩ := complete w (t-4) h.1
  have g := bounds w j
  rw [←e,run] at h
  exact ⟨j,by omega,h⟩

end Rule30.WriteChain.Strip.Head
