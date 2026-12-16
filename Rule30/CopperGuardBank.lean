import Rule30.CopperGuardMarchResult
import Rule30.RayPeriod

/-!
An arbitrary nonempty truth table. A request for entry i contains
the coded prefix of length i and a final one. No bit from entry i
or its suffix occurs in this word. The first generated command has
the same elapsed Binary age for every requested entry.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body appended)

def code : Word → Word
  | [] => []
  | b::w => false::b::false::true::false::code w
def inverse : Word → Word
  | [] => []
  | b::w => true::(!b)::true::false::true::inverse w
def output (b : Bool) (y : Word) : Word := b::b::(!b)::true::inverse y
def input (x : Word) : Word := code x++[true]
def finish (t : Word) := 5*t.length
def index (x : Word) := finish x+1
def delay (t : Word) := 1+2*body (inverse t)

theorem join (x y : Word) :
    code (x++y)=code x++code y ∧ inverse (x++y)=inverse x++inverse y := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih => simp [code,inverse,ih.1,ih.2]

theorem length (x : Word) :
    (code x).length=finish x ∧ (inverse x).length=finish x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    simp only [code,inverse,List.length_cons,ih.1,ih.2,finish]
    unfold finish at ih
    omega

theorem size (x : Word) : (input x).length=index x := by
  rw [input,List.length_append,(length _).1]
  rfl

theorem sum (x : Word) : body (code x)+body (inverse x)+3=3*2^finish x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [show finish (b::x)=finish x+5 by simp [finish,Nat.mul_succ],Nat.pow_add]
    cases b <;> simp only [code,inverse,body,Bool.toNat_true,Bool.toNat_false,
      Bool.not_true,Bool.not_false] <;> omega

theorem twice (b : Bool) (y : Word) : body (inverse (b::y))=2*body (output b y) := by
  cases b <;> simp only [inverse,output,body,Bool.toNat_true,Bool.toNat_false,
    Bool.not_true,Bool.not_false] <;> omega

theorem balance (x : Word) (b : Bool) (y : Word) :
    age 0 (input x)+delay (x++b::y)=age (index x) (output b y) := by
  rw [age,age,Nat.pow_zero,Nat.one_mul,input,appended,(length _).1,
    show body [true]=2 from rfl,delay,(join ..).2,appended,(length _).2,twice,index,
    Nat.pow_succ,Nat.mul_add _ _ 5,Nat.mul_assoc (2^finish x),
    Nat.mul_left_comm (2^finish x) 2 (2*body (output b y))]
  have := sum x
  omega

def stages : Word → List Word
  | [] => []
  | b::y => output b y::[]::[true]::[]::[false]::stages y
def extra : Word → Word
  | [] => []
  | b::y => output b y++[true,false]++extra y
def packet (b : Bool) (y : Word) : Word :=
  (if b then [true] else [])++[false]++extra y
def room (t : Word) := (extra t).length
def width (t : Word) := finish t+1+room t
def crown (t : Word) := List.replicate (width t) true
def blank (t : Word) := List.replicate (room t) ([]:Word)
def rules (t : Word) := stages t++crown t::blank t

theorem stageCount (t : Word) : (stages t).length=finish t := by
  induction t with
  | nil => rfl
  | cons b t ih => simp [stages,ih,finish,Nat.mul_succ]

theorem ruleCount (t : Word) : (rules t).length=width t := by
  rw [rules,List.length_append,stageCount,List.length_cons,blank,List.length_replicate,width]
  omega

theorem positive (t : Word) : 0<width t := by unfold width;omega

def program (t : Word) : CTS.Program :=
  ⟨(rules t).length,by rw [ruleCount];exact positive _, (rules t).get⟩

theorem many (t : Word) : (program t).size=width t := ruleCount t

theorem table (t : Word) : List.ofFn (program t).rules=rules t := by
  apply List.ext_getElem
  · simp [program]
  intro i h e
  rw [List.getElem_ofFn]
  rfl

end Rule30.Copper.GuardBank
