import Rule30.Crossing.Phases
import Rule30.Packet

/-!
A 32-tick instruction rewrite. The data determine whether the next
mode bit is retained or inverted. Only eleven consecutive cells and
a blank right side are needed. The left side is arbitrary.
-/
namespace Rule30.Recode
open MovingCounter PhaseReader Packet Plan.Packed

/-- Mode C followed by 01110 and the register A110B, low bit first. -/
def word (c a b : Bool) : Nat := 412 + c.toNat + 64*a.toNat + 1024*b.toNat

def Stores (x : Row) (c a b : Bool) := ∀ i : Nat, x i = (word c a b).testBit i

def seed (c a b : Bool) : Row := fun j =>
  if j < 0 then false else (word c a b).testBit j.toNat

theorem initial (c a b : Bool) : Stores (seed c a b) c a b := by
  intro i
  simp [seed, show ¬ (↑i:Int)<0 by omega]

variable {x : Row} {a b c : Bool}

private theorem right {u : Nat} (h : ∀ i : Nat, x i = u.testBit i) (t i : Nat) :
    front x t i = (evolve u t).testBit i := by
  induction t generalizing x u with
  | zero => simpa [evolve,front,run] using h i
  | succ t ih =>
    have later : ∀ r : Nat, front x 1 r = (update 1 u).testBit r := by
      intro r
      have eq := update_bit (L:=1) (i:=r) (j:=0) u
      simp only [bit,Nat.one_mul,Nat.add_zero, ← h] at eq
      rw [eq,front]
      simp only [run,step]
      congr 2 <;> omega
    rw [evolve, ← ih later]
    rw [show t+1 = 1+t by omega, combine]

theorem read (h : Stores x c a b) :
    Command (atSite x 6) c ∧ Register (atSite x 6) a b := by
  have tab (c a b : Bool) : Command (atSite (seed c a b) 6) c ∧
      Register (atSite (seed c a b) 6) a b := by
    constructor <;> constructor <;> decide +revert +kernel
  have eq (i : Int) (lo : -6 ≤ i) :
      atSite x 6 i = atSite (seed c a b) 6 i := by
    have t := h (6+i).toNat
    rw [Int.toNat_of_nonneg (by omega : (0:Int) ≤ 6+i)] at t
    simp [atSite,seed,t,show ¬(6:Int)+i < 0 by omega]
  obtain ⟨p,q⟩ := tab c a b
  constructor <;> constructor <;> rw [eq _ (by decide)]
  · exact p.mode
  · exact p.at5
  · exact p.at4
  · exact p.at3
  · exact p.at2
  · exact p.at1
  · exact q.low
  · exact q.at1
  · exact q.at2
  · exact q.at3
  · exact q.high

theorem execute (h : Stores x c a b) :
    Register (front x 4) (a ^^ !c) (b ^^ !a) := by
  obtain ⟨p,q⟩ := read h
  have e := q.act p
  have same : turn (atSite x 6) = front x 4 := by
    funext i
    rw [turn,shift,front]
    congr 1
    omega
  rwa [same] at e

private theorem table (c a b : Bool) :
    evolve (word c a b) 32 = word (c ^^ (a && b)) a b := by
  decide +revert +kernel

/-- All ten following cells, including both inputs, reappear. The mode
cell is physically rewritten by the AND of the two inputs. -/
theorem rewrite (h : Stores x c a b) :
    Stores (front x 32) (c ^^ (a && b)) a b := by
  intro i
  rw [right h,table]

def mode (c a b : Bool) : Nat → Bool
  | 0 => c
  | n+1 => mode c a b n ^^ (a && b)

theorem orbit (h : Stores x c a b) (n : Nat) :
    Stores (front x (32*n)) (mode c a b n) a b := by
  induction n with
  | zero => simpa [front,run,mode,Stores] using h
  | succ n ih => rw [Nat.mul_succ,combine,mode]; exact rewrite ih

theorem readout (h : Stores x c a b) (n : Nat) :
    run x (32*n) (32*n) = mode c a b n ∧
    run x (32*n+4) (32*n+4) = (a ^^ !mode c a b n) := by
  have data := orbit h n
  have ctl := (read data).1.mode
  have out := (execute data).low
  rw [← combine] at out
  simpa [atSite,front] using And.intro ctl out

end Rule30.Recode
