import Rule30.CopperGuardFork

/-!
Every stored input bit is read and rewritten, including zeros.
The short branch uses an extra full copy pass. The generated
heads on the two branches differ, and every payload bit agrees.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Siren (after add)
open Queue.Flare.Focus.Path (state plus)

variable (p : Program)

theorem slot (k : Nat) (h : k≤10) : k%span p=k :=
  Nat.mod_eq_of_lt (by have := large p;omega)

theorem load (w v : Word) :
    after (cfg p 1 (blocks (literal p) w++v)) (cost p w)=
      cfg p 1 (v++blocks (record p) w) := by
  apply many
  intro b u
  have h : 6+b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [literal,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl

theorem copy (w v : Word) :
    after (cfg p 3 (blocks (record p) w++v)) (cost p w)=
      cfg p 3 (v++blocks (record p) w) := by
  apply many
  intro b u
  have h : 4+b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [record,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl

theorem convert (w v : Word) :
    after (cfg p 5 (blocks (record p) w++v)) (cost p w)=
      cfg p 5 (v++encode w) := by
  apply many
  intro b u
  have h : 4+b.toNat<span p := by have := large p;cases b <;> simp [Bool.toNat] <;> omega
  rw [record,read _ _ _ h,slot _ _ (by cases b <;> decide)]
  cases b <;> rfl

def cycle (w : Word) := 2+cost p w
def early (w : Word) := 1+cost p w
def index (w : Word) := early p w+cycle p w
def send (w : Word) := index p w+cycle p w
def extra (w : Word) (b : Bool) := if b then true::zeros (cycle p w-1) else []
def input (w : Word) (b : Bool) := true::(blocks (literal p) w++extra p w b)
def output (w : Word) (b : Bool) := flag b++blocks (record p) w
def current (w : Word) (b : Bool) := state (program p) (input p w b)
def start (w : Word) (b : Bool) := CTS.initial (program p) (input p w b)

theorem length (w : Word) :
    (input p w false).length=early p w ∧ (input p w true).length=index p w := by
  simp [input,extra,zeros,literalSize,early,index,cycle];omega

theorem lengthOutput (w : Word) (b : Bool) : (output p w b).length=cycle p w := by
  rw [output,List.length_append,recordSize]
  rfl

theorem transition (w : Word) (b : Bool) (i j : Nat) :
    current p w b (i+j)=after (current p w b i) j := plus _ i j

theorem store (w : Word) (b : Bool) :
    current p w b (early p w)=cfg p 1 (extra p w b++output p w true) := by
  rw [early,transition]
  change after (CTS.next (cfg p 0 (true::(blocks (literal p) w++extra p w b)))) _=_
  rw [step,if_pos rfl,slot _ _ (by decide),List.append_assoc,load,List.append_assoc]
  rfl

theorem fresh (w : Word) :
    after (cfg p 1 (output p w true)) (cycle p w)=cfg p 3 (output p w false) := by
  rw [cycle,add]
  change after (CTS.next (CTS.next (cfg p 1 (true::true::blocks (record p) w)))) _=_
  rw [step,if_pos rfl,slot _ _ (by decide),show rule p 1=[] from rfl,List.append_nil,
    step,if_pos rfl,slot _ _ (by decide),show rule p 2=flag false from rfl,copy]
  rfl

theorem hold (w : Word) :
    after (cfg p 1 (extra p w true++output p w true)) (cycle p w)=cfg p 3 (output p w true) := by
  have a : cycle p w=1+(cycle p w-1) := by unfold cycle;omega
  conv => lhs;arg 2;rw [a]
  rw [add,extra,if_pos rfl,List.cons_append]
  change after (CTS.next (cfg p 1 (true::(zeros (cycle p w-1)++output p w true)))) _=_
  rw [step,if_pos rfl,slot _ _ (by decide),show rule p 1=[] from rfl,List.append_nil,skip,
    show 1+1+(cycle p w-1)=3+w.length*span p by unfold cycle cost;omega,cyclic]

theorem generated (w : Word) (b : Bool) :
    current p w b (index p w)=cfg p 3 (output p w b) := by
  rw [index,transition,store]
  cases b
  · exact fresh p w
  exact hold p w

end Rule30.Copper.GuardFork
