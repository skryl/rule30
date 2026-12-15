import Rule30.DoublePortLift

/-!
Two more rays expose both signed registers modulo four.
The top 28 rays are unchanged. The additional rays return to
their initial state after 64 commands, including for negative data.
-/
namespace Rule30.Double.Wide
open Rotor.Front.Pair.Compass.Four (sweep)
open Mask (Table lift)

/-- Binary digit one, using Euclidean division also on negative inputs. -/
def high (z : Int) := decide (z/2%2=1)

private def index (s : State) := 4*s.a.val+2*s.p.toNat+s.q.toNat

def lowB (s : State) :=
  high s.b ^^ (0xffa5cc639cf96006:Nat).testBit (index s)

def lowC (s : State) :=
  high s.c ^^ (0x8d128b8217be7172474124441d7be112:Nat).testBit
    (2*index s+(high s.b).toNat)

def word (s : State) := 4*s.code+2*(lowB s).toNat+(lowC s).toNat

def code (m : Table) (s : State) := word (lift m s)

theorem split (m : Table) (s : State) :
    ∃ u : Port, ∃ d : Fin 4, code m s=4*u.code+d.val := by
  let z := lift m s
  have small : 2*(lowB z).toNat+(lowC z).toNat<4 := by
    cases lowB z <;> cases lowC z <;> decide
  exact ⟨z.port,⟨_,small⟩,Nat.add_assoc ..⟩

theorem top (m : Table) (s : State) : code m s >>> 2=Mask.code m s := by
  rw [code,word,← Mask.lift_code,Nat.shiftRight_eq_div_pow]
  generalize (lift m s).code=x
  cases lowB (lift m s) <;> cases lowC (lift m s) <;> simp <;> omega

theorem lead (m : Table) (s : State) : 2^29≤code m s ∧ code m s<2^30 := by
  obtain ⟨u,d,h⟩ := split m s
  have := u.lead
  omega

theorem high_shift (z i : Int) : high (z+4*i)=high z := by
  rw [high,high,show (z+4*i)/2%2=z/2%2 by omega]

theorem word_shift (s : State) (i j : Int) : word (s.shift (2*i) (4*j))=word s := by
  have b : (s.shift (2*i) (4*j)).b=s.b+4*i := by simp only [State.shift];omega
  have c : (s.shift (2*i) (4*j)).c=s.c+4*j := rfl
  have p : (s.shift (2*i) (4*j)).p=s.p := by
    rw [State.p,State.p,b,show (s.b+4*i)%2=s.b%2 by omega]
  have q : (s.shift (2*i) (4*j)).q=s.q := by
    rw [State.q,State.q,c,show (s.c+4*j)%2=s.c%2 by omega]
  simp only [word,State.code,State.port,lowB,lowC,index,p,q,b,c,high_shift]
  rfl

def small (a : Fin 16) (b c : Fin 4) : State := ⟨a,b.val,c.val⟩

theorem reduce (s : State) :
    ∃ b c : Fin 4, ∃ i j : Int, s=(small s.a b c).shift (2*i) (4*j) := by
  refine ⟨⟨(s.b%4).toNat,by omega⟩,⟨(s.c%4).toNat,by omega⟩,s.b/4,s.c/4,?_⟩
  simp only [State.shift,small]
  rw [show ((s.b%4).toNat:Int)+2*(2*(s.b/4))=s.b by omega,
    show ((s.c%4).toNat:Int)+4*(s.c/4)=s.c by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem finite : ∀ (a : Fin 16) (b c : Fin 4),
    sweep 1 (word (small a b c)) 64=word (small a b c).next := by
  decide +kernel

theorem word_step (s : State) : sweep 1 (word s) 64=word s.next := by
  obtain ⟨b,c,i,j,h⟩ := reduce s
  rw [h,State.shift_next,word_shift,word_shift,finite]

theorem code_step (m : Table) (s : State) :
    sweep 1 (code m s) 64=code m (Mask.step m s) := by
  rw [code,code,word_step,Mask.lift_step]

theorem code_steps (m : Table) (s : State) (n : Nat) :
    sweep 1 (code m s) (64*n)=code m (iterateSource (Mask.step m) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,← power_sweep,power_plus,power_sweep 64,
      code_step,power_sweep,ih,iterateSource]

theorem code_period (m : Table) (s : State) :
    sweep 1 (code m s) 4096=code m s := by
  rw [show 4096=64*32+64*32 by decide,← power_sweep,power_plus,power_sweep,
    power_sweep,code_steps,code_steps,Mask.step32,Mask.step32]
  have e : (⟨s.a,s.b-30-30,s.c-16-16⟩ : State)=s.shift (2*(-15)) (4*(-8)) := by
    simp [State.shift];constructor <;> omega
  rw [e,code,code,Mask.lift_shift,word_shift]

end Rule30.Double.Wide
