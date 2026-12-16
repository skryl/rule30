import Rule30.CopperGuardForkRead

/-!
One generated true appends one zero. Moving the same encoded
payload one slot later activates the simulated program. Without
that offset every data slot faces an empty rule.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Siren (after add)

def shift (b : Bool) : Word := if b then [false] else []

theorem dispatch (p : Program) (w : Word) (b : Bool) :
    current p w b (send p w)=cfg p 5 (shift b++encode w) := by
  rw [send,transition,generated,cycle,add]
  change after (CTS.next (CTS.next (cfg p 3 (b::true::blocks (record p) w)))) _=_
  rw [step,slot _ _ (by decide),List.cons_append,step,if_pos rfl,slot _ _ (by decide),
    show rule p 4=[] from rfl,List.append_nil,convert]
  rfl

theorem append (v w : Word) : encode (v++w)=encode v++encode w := by
  unfold encode
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.cons_append,blocks,blocks,ih,List.append_assoc]

theorem size (w : Word) : (encode w).length=12*w.length := by
  unfold encode
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.length_append,ih,List.length_cons,show (symbol b).length=12 from rfl]
    omega

theorem wrap (p : Program) (a j : Nat) (h : a<12) :
    (a+12*j)%span p=a+12*(j%p.size) := by
  have g : j%p.size<p.size := Nat.mod_lt _ p.positive
  rw [span,←Nat.add_mod_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt (by omega)]

theorem inactive (p : Program) (j : Nat) : rule p ((5+12*j)%span p)=[] := by
  rw [wrap _ _ _ (by decide)]
  unfold rule
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem active (p : Program) (j : Fin p.size) :
    rule p ((6+12*j.val)%span p)=encode (p.rules j) := by
  rw [wrap _ _ _ (by decide),Nat.mod_eq_of_lt j.isLt]
  unfold rule
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  apply congrArg encode
  apply congrArg p.rules
  apply Fin.ext
  simp only [show (6+12*j.val)/12=j.val by omega,Nat.mod_eq_of_lt j.isLt]

theorem runSymbol (p : Program) (k : Nat) (b : Bool) (v : Word) :
    after (cfg p k (encode (b::v))) 12=
      cfg p (k+12) (encode v++if b then rule p (k%span p) else []) := by
  change after (cfg p k (b::(zeros 11++encode v))) (1+11)=_
  rw [add]
  change after (CTS.next (cfg p k (b::(zeros 11++encode v)))) 11=_
  rw [step,List.append_assoc,skip,show k+1+11=k+12 by omega]

theorem drains (p : Program) (j : Nat) (w : Word) :
    CTS.halted (after (cfg p (5+12*j) (encode w)) (12*w.length)) := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 12,add,runSymbol,inactive,
      show (if b=true then ([]:Word) else [])=[] by simp,List.append_nil,
      show 5+12*j+12=5+12*(j+1) by omega]
    exact ih _

def stop (p : Program) (w : Word) := send p w+12*w.length
def enter (p : Program) (w : Word) := send p w+1

theorem empty (p : Program) (w : Word) : CTS.halted (current p w false (stop p w)) := by
  rw [stop,transition,dispatch]
  exact drains p 0 w

def lift {p : Program} (s : Config p) :=
  cfg p (6+12*s.phase.val) (encode s.tape)

theorem startHigh (p : Program) (w : Word) :
    current p w true (enter p w)=lift (CTS.initial p w) := by
  rw [enter,transition,dispatch]
  change CTS.next (cfg p 5 (false::encode w))=_
  rw [step,if_neg Bool.false_ne_true,List.append_nil]
  rfl

theorem rotate (p : Program) (j : Nat) (v : Word) :
    cfg p (6+12*j) v=cfg p (6+12*(j%p.size)) v := by
  simp only [cfg,wrap _ _ _ (by decide : 6<12),Nat.mod_mod]

theorem stepLift {p : Program} (s : Config p) :
    after (lift s) 12=lift (CTS.next s) := by
  cases s with
  | mk j w =>
    cases w with
    | nil => rfl
    | cons b w =>
      change after (cfg p (6+12*j.val) (encode (b::w))) 12=_
      rw [runSymbol,active,show 6+12*j.val+12=6+12*(j.val+1) by omega,rotate]
      cases b <;> simp [lift,CTS.next,append]

end Rule30.Copper.GuardFork
