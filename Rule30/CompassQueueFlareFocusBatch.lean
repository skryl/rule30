import Rule30.CompassQueueFlareFocusAge

/-! In the first pass, the launch time at the end of a prefix
depends on that prefix and the length of the untouched suffix.
No bit of the remaining suffix is used to set this time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Pulse (Word)
open Fast (Clock)
open CTS (Program Config initial next)

def batch (p : Program) (j : Nat) : Word → Word
  | [] => []
  | b::v => production p j b ++ batch p (j+3) v

def address (u : Word) := 3*u.length

def duration (p : Program) (u : Word) (l : Nat) :=
  2^(address u)-launch 0 u+2^(address u+3*l)*body (batch p 0 u)

def cfg (p : Program) (j : Nat) (w : Word) : Config p := ⟨Queue.phase p j,w⟩

theorem step (p : Program) (j : Nat) (b : Bool) (u : Word) :
    next (cfg p j (b::u))=cfg p (j+3) (u++production p j b) := by
  cases b <;> simp [cfg,next,production] <;> apply Fin.ext <;> exact rotation p j

theorem pass (p : Program) (j : Nat) (u w : Word) :
    iterateSource next (cfg p j (u++w)) u.length=
      cfg p (j+address u) (w++batch p j u) := by
  induction u generalizing j w with
  | nil => simp [batch,address,iterateSource]
  | cons b u ih =>
    rw [List.length_cons,List.cons_append,iterateSource,step,List.append_assoc,ih,
      List.append_assoc,batch,show j+3+address u=j+address (b::u) by simp [address];omega]

theorem started (p : Program) (w : Word) : initial p w=cfg p 0 w := by
  rfl

theorem complete (p : Program) (u w : Word) :
    iterateSource next (initial p (u++w)) u.length=
      cfg p (address u) (w++batch p 0 u) := by
  rw [started,pass,Nat.zero_add]

theorem stamp (p : Program) (u w : Word) :
    launch 0 (u++w)+duration p u w.length=
      launch (address u) (w++batch p 0 u) := by
  have a : launch 0 u≤2^(address u) := by
    have b := (Queue.range 0 u).2
    rw [limit,Nat.zero_add] at b
    exact b
  rw [duration,added,added,formula (address u) w,Nat.mul_add,Nat.mul_one,
    limit,limit,Nat.zero_add,show 3*u.length=address u from rfl]
  omega

theorem state {c : Clock} (p : Program) {u w : Word} (e : c.E=launch 0 (u++w)) :
    c.State (iterateSource next (initial p (u++w)) u.length) (duration p u w.length) := by
  rw [complete]
  exact ⟨address u,rfl,by rw [e];exact stamp ..⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
