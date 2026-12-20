import Rule30.GridRevisitPhaseDelayPins
import Rule30.HiddenFollowTallyControl

/-!
Each enabled source instruction contributes the current live
register value to a signed total and then updates it. Scale the
contribution to one complete delay unit, and balance the fixed
overhead independently of the register values.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
open HiddenFollow.Phase hiding total
open Tally (Job assemble total result contact ray)
open Unary (Op Program)
open Ruler (frame)

def widen (f : Job) := List.replicate 72 (⟨f.count,.hold⟩ : Job) ++ [f]
def block : List Job := [⟨false,.one⟩] ++ List.replicate 9 ⟨true,.hold⟩ ++
  List.replicate 2 ⟨false,.hold⟩
def balance (n : Nat) := (List.replicate n block).flatten
def core (u : List Job) := u.flatMap widen
def code (u : List Job) := core u++balance u.length
def rail := List.replicate 22 false ++ (List.replicate 10 [true,false]).flatten ++
  List.replicate 8 true ++ [false]

theorem strand : distance rail=49113 ∧ rail.length=51 ∧ finish .low rail=.low ∧
    5151+elapsed .low rail=2482*17 := by decide +kernel

theorem combine (d : Bool) (u v : List Job) :
    total d (u++v)=total d u+total (result d u) v ∧
    result d (u++v)=result (result d u) v := by
  induction u generalizing d with
  | nil => simp [total,result]
  | cons f u ih =>
    rw [List.cons_append,total,total,result,result,(ih _).1,(ih _).2,Int.add_assoc]
    exact ⟨rfl,rfl⟩

theorem unit (d : Bool) (f : Job) : (widen f).length=73 ∧
    total d (widen f)=73*f.delta d ∧ result d (widen f)=f.op.apply d := by
  obtain ⟨b,w⟩ := f
  cases d <;> cases b <;> cases w <;> decide +kernel

theorem widen_all (d : Bool) (u : List Job) : (core u).length=73*u.length ∧
    total d (core u)=73*total d u ∧ result d (core u)=result d u := by
  induction u generalizing d with
  | nil => cases d <;> decide
  | cons f u ih =>
    have h : core (f::u)=widen f++core u := by rw [core,List.flatMap_cons];rfl
    obtain ⟨l,r,g⟩ := unit d f
    obtain ⟨q,s,v⟩ := ih (f.op.apply d)
    rw [h,List.length_append,List.length_cons,(combine d _ _).1,(combine d _ _).2,
      l,r,g,q,s,v,total,result]
    exact ⟨by omega,by omega,rfl⟩

theorem bias (d : Bool) (n : Nat) :
    (balance n).length=12*n ∧ total d (balance n)=9*↑n := by
  induction n generalizing d with
  | zero => cases d <;> decide
  | succ n ih =>
    have h : balance (n+1)=block++balance n := by rw [balance,List.replicate_succ];rfl
    have e : block.length=12 ∧ total d block=9 := by cases d <;> decide
    rw [h,List.length_append,e.1,(combine d _ _).1,e.2,(ih _).2,(ih d).1]
    omega

theorem counts (d : Bool) (u : List Job) :
    (code u).length=85*u.length ∧ total d (code u)=73*total d u+9*↑u.length := by
  obtain ⟨l,q,e⟩ := widen_all d u
  rw [code,List.length_append,l,(bias d u.length).1,(combine d _ _).1,q,(bias _ _).2]
  exact ⟨by omega,rfl⟩

def key (d : Bool) (u : List Job) := ((17:Int)+317*↑u.length-total d u).toNat
def anchor (n : Nat) := ray (85*n)-49113

theorem index (d : Bool) (u : List Job) :
    0<key d u ∧ ↑(key d u)+total d u=(17:Int)+317*↑u.length := by
  have e := Tally.bound d u
  unfold key
  omega

theorem timing (d : Bool) (u : List Job) :
    contact d (code u)+elapsed State.low rail=2482*key d u := by
  have e := (Tally.clock d (code u)).2
  obtain ⟨l,r⟩ := counts d u
  have t := strand.2.2.2
  have m := (index d u).2
  rw [l,r] at e
  omega

end Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
