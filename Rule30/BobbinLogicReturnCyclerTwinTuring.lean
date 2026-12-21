import Rule30.BobbinLogicReturnCyclerTwinTape

/-!
A single pair of finite control words for a machine, observation bound
and initial state. The entire finite initial tape, including the symbol
under the head, is supplied in two independent unary populations.
All the reported bits come from one binary FIFO run at a common
period measured in sweeps. The number of bit commands per sweep varies.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin

theorem Walk.append {σ : Type} {code : σ → Digit → Op} {f : σ → Digit → σ}
    {s u v : σ} {n y j m a b t h : Nat} {rs qs : List Digit}
    (g : Walk code f s n y rs u j m t) (p : Walk code f u j m qs v a b h) :
    Walk code f s n y (rs++qs) v a b (t+h) := by
  induction g with
  | stop => rw [List.nil_append,Nat.zero_add]; exact p
  | next e _ ih => rw [List.cons_append,Nat.add_assoc]; exact .next e (ih p)

namespace Turing
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
variable {σ : Type} (m : Machine σ) (test : Test σ)

def run (c : Config σ) : Nat → Config σ
  | 0 => c
  | n+1 => step m (run c n)

theorem visits (c : Config σ) (n : Nat) :
    let d := run m c n
    ∃ rs, rs.length=2*n ∧
      Walk (code m test) (nextPhase m) (atHead c) (encode c.west) (encode c.east)
        rs (atHead d) (encode d.west) (encode d.east) (244*n) := by
  induction n with
  | zero => exact ⟨[],rfl,.stop _ _ _⟩
  | succ n ih =>
    obtain ⟨rs,h,g⟩ := ih
    refine ⟨rs++probes (run m c n),?_,?_⟩
    · rw [List.length_append,h,Nat.mul_succ];rfl
    · rw [run,Nat.mul_succ]
      exact g.append (twice m test _)

def start (k : Nat) (c d : Tape) (b : Bool) (west east : List Bool) :=
  input (2*k+2) false c d (encode (b::east)) (encode west)

theorem initial (c : Config σ) :
    Walk (code m test) (nextPhase m) (.take c.state)
      (encode (c.head::c.east)) (encode c.west) [digit c.head]
      (atHead c) (encode c.west) (encode c.east) 48 := by
  have h : sense (digit c.head)=c.head := by cases c.head <;> rfl
  rw [encode]
  refine Walk.next (t:=0) ((show ∀b, Legal (digit b) by decide) c.head) ?_
  rw [nextPhase,h,code,popped]
  exact .stop _ _ _

theorem output (s : σ) (b : Bool) (r : Digit) :
    (code m test (.head s b) r).showBit=test s b := by
  rw [code]
  split <;> rfl

theorem observe (k : Nat) (s : σ) :
    ∃ c d, ∀ (b : Bool) (west east : List Bool) (n : Nat), n≤k →
      let w := start k c d b west east
      let z := run m ⟨s,b,west,east⟩ n
      (line source w (stamp w (244*n+91)))[2]?=some (test z.state z.head) := by
  obtain ⟨c,d,g⟩ := binary (positive m test) (nextPhase m) (2*k+2) (.take s) false
  refine ⟨c,d,fun b west east n l => ?_⟩
  let a : Config σ := ⟨s,b,west,east⟩
  obtain ⟨rs,j,t⟩ := visits m test a n
  have h := (initial m test a).append t
  rw [unpack (run m a n).west] at h
  have z := g _ _ _ _ _ _ _ _ h (by rw [List.length_append,j];simp;omega)
    (valid _)
  rw [show 48+244*n+43=244*n+91 by omega,atHead,output] at z
  exact z

end Turing
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
