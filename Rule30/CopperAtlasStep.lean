import Rule30.CopperAtlasPass

/-! The two generated highs each move the regenerated payload one position. Exactly two offsets enable the inner machine. Either smaller offset consumes the entire payload without writing. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
theorem released (p : Program) (w : Word) (a b : Bool) :
    current p w a b (send p w+5)=cfg p 15
      (blocks (second p) w++zeros (count a b)) := by
  rw [transition,decision]
  change CTS.next (CTS.next (CTS.next (CTS.next (CTS.next (cfg p 10
    (a::b::true::true::false::blocks (second p) w))))))=_
  cases a <;> cases b <;> simp only [step,if_pos rfl,if_neg Bool.false_ne_true,
    List.cons_append,List.append_nil,List.append_assoc,slot p (10) (by decide),
    show rule p 10=[false] from rfl,slot p (10+1) (by decide),
    show rule p 11=[false] from rfl,slot p (10+1+1) (by decide),
    show rule p 12=[] from rfl,slot p (10+1+1+1) (by decide),
    show rule p 13=[] from rfl,slot p (10+1+1+1+1) (by decide),
    show rule p 14=[] from rfl] <;> rfl

theorem dispatch (p : Program) (w : Word) (a b : Bool) :
    current p w a b (finish p w)=cfg p 15 (zeros (count a b)++encode w) := by
  rw [finish,transition,released,convert]

theorem entry (p : Program) (w : Word) (a b : Bool) :
    current p w a b (enter p w a b)=cfg p (15+count a b) (encode w) := by
  rw [enter,transition,dispatch,skip]

theorem append (v w : Word) : encode (v++w)=encode v++encode w := by
  unfold encode
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.cons_append,blocks,blocks,ih,List.append_assoc]

theorem size (w : Word) : (encode w).length=24*w.length := by
  unfold encode
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,List.length_append,ih,List.length_cons,show (symbol b).length=24 from rfl]
    omega

theorem wrap (p : Program) (a j : Nat) (h : a<24) :
    (a+24*j)%span p=a+24*(j%p.size) := by
  have g : j%p.size<p.size := Nat.mod_lt _ p.positive
  rw [span,←Nat.add_mod_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt (by omega)]


theorem inactive (p : Program) (h j : Nat) (v : 15≤h) (u : h≤16) :
    rule p ((h+24*j)%span p)=[] := by
  rw [wrap _ _ _ (by omega)]
  unfold rule
  rw [if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega)]

theorem enabled (p : Program) (j : Fin p.size) :
    rule p ((17+24*j.val)%span p)=encode (p.rules j) := by
  rw [wrap _ _ _ (by decide),Nat.mod_eq_of_lt j.isLt]
  unfold rule
  rw [if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),
    if_neg (by omega),if_pos (by omega)]
  apply congrArg encode
  apply congrArg p.rules
  apply Fin.ext
  simp only [show (17+24*j.val)/24=j.val by omega,Nat.mod_eq_of_lt j.isLt]

theorem runSymbol (p : Program) (k : Nat) (b : Bool) (v : Word) :
    after (cfg p k (encode (b::v))) 24=
      cfg p (k+24) (encode v++if b then rule p (k%span p) else []) := by
  change after (cfg p k (b::(zeros 23++encode v))) (1+23)=_
  rw [add]
  change after (CTS.next (cfg p k (b::(zeros 23++encode v)))) 23=_
  rw [step,List.append_assoc,skip,show k+1+23=k+24 by omega]

theorem drains (p : Program) (h j : Nat) (v : 15≤h) (u : h≤16) (w : Word) :
    CTS.halted (after (cfg p (h+24*j) (encode w)) (24*w.length)) := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 24,add,runSymbol,inactive _ _ _ v u,
      show (if b=true then ([]:Word) else [])=[] by simp,List.append_nil,
      show h+24*j+24=h+24*(j+1) by omega]
    exact ih _


theorem empty (p : Program) (w : Word) (a b : Bool) (h : active a b) :
    halted (current p w a b (stop p w a b)) := by
  rw [stop,transition,entry]
  have u : count a b≤1 := by cases a <;> cases b <;> first | decide | contradiction
  exact drains p (15+count a b) 0 (by omega) (by omega) w

def lift {p : Program} (s : Config p) :=
  cfg p (17+24*s.phase.val) (encode s.tape)


theorem startHigh (p : Program) (w : Word) :
    current p w true true (enter p w true true)=lift (CTS.initial p w) := by
  rw [entry];rfl

theorem rotate (p : Program) (j : Nat) (v : Word) :
    cfg p (17+24*j) v=cfg p (17+24*(j%p.size)) v := by
  simp only [cfg,wrap _ _ _ (by decide : 17<24),Nat.mod_mod]

theorem stepLift {p : Program} (s : Config p) :
    after (lift s) 24=lift (CTS.next s) := by
  cases s with
  | mk j w =>
    cases w with
    | nil =>
      rw [Siren.freeze (show halted (lift (p:=p) ⟨j,[]⟩) from rfl)]
      rfl
    | cons b w =>
      change after (cfg p (17+24*j.val) (encode (b::w))) 24=_
      rw [runSymbol,enabled,show 17+24*j.val+24=17+24*(j.val+1) by omega,rotate]
      cases b <;> simp [lift,CTS.next,append]

end Rule30.Copper.Atlas
