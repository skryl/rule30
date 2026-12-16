import Rule30.CopperGuardBurst
import Rule30.CopperStart

/-!
At a uniform challenge after a packet launch, controls pass the
test while both data values and the empty state stop at rank j+1.
The challenge is fixed independently of the surviving suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (Panel limit body launch)
open Siren (Tape train)
open Copper (watch view pair lag site)

def trail (n : Nat) : Word := [true,true,false]++render (train n)
def shift (j n : Nat) := watch j (trail n)

theorem span (j n : Nat) : limit (j+3) (trail n)=j+12*(n+1) := by
  simp [limit,trail,length,train];omega

theorem base (j : Nat) : shift j 0=1609*2^j := by
  rw [shift,Copper.scale,Nat.mul_comm 1609]
  rfl

theorem form (j n : Nat) :
    ∃ d, shift j n=2^j*(8*d+1) := by
  let z := trail n
  have e := Queue.bounded z
  refine ⟨2^(3*z.length)-body z-1,?_⟩
  rw [shift,Copper.scale,Nat.pow_add]
  exact congrArg (2^j*·) (by change 8*2^(3*z.length)-(7+8*body z)=_;omega)

variable (q : Panel) (j n : Nat)

theorem vacant :
    q.touch (view q j (trail n) []) (j+1) := by
  obtain ⟨d,e⟩ := form j n
  change q.touch (q.after (q.deck j []) (shift j n)) _
  rw [Queue.Panel.deck,q.clock,Queue.vacant,e]
  have g : 2^j+2^j*(8*d+1)=2^(j+1)*(2*(2*d)+1) := by
    rw [Nat.add_comm,←Nat.mul_succ,Nat.pow_succ,Nat.mul_assoc]
    exact congrArg (2^j*·) (by omega)
  rw [g];exact q.tagged ..

theorem positive (w : Word) :
    ∃ l, j+3≤l ∧ q.touch (view q j (trail n) (true::w)) l := by
  obtain ⟨d,e⟩ := form j n
  obtain ⟨r,m,f⟩ := Ruler.decompose (body w+d+1) (by omega)
  refine ⟨j+3+r,by omega,?_⟩
  have g : launch j (true::w)+shift j n=2^(j+3+r)*(2*m+1) := by
    rw [Queue.formula,e,←Nat.mul_add,Nat.pow_add 2 (j+3) r,
      Nat.mul_assoc,←f,Nat.pow_add 2 j 3,Nat.mul_assoc]
    apply congrArg (2^j*·)
    simp [body,Bool.toNat];omega
  change q.touch (q.after (q.deck j (true::w)) (shift j n)) _
  rw [Queue.Panel.deck,q.clock,g]
  exact q.tagged ..

theorem depth (v : Tape) :
    q.touch (view q j (trail n) (render (train (n+1)++v))) (j+12*(n+1)) := by
  rw [←span,Siren.more,List.cons_append,render,join,←List.append_assoc]
  exact Copper.high q j (trail n) (render v)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
