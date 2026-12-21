import Rule30.BobbinLogicReturnCyclerRelayHead

/-! Count phase-one high commands on a given interval of the source.
The total across the launch is independent of both register magnitudes,
once the branch is fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 18000

def oneAt (w : Word) (t : Nat) :=
  if phase t=1 ∧ (line source w t).head?=some true then 1 else 0

def cost (w : Word) (t : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => oneAt w t + cost w (t+1) d

theorem joinCost (w : Word) (t d e : Nat) :
    cost w t (d+e)=cost w t d+cost w (t+d) e := by
  induction d generalizing t with
  | zero => simp [cost]
  | succ d ih =>
    rw [Nat.succ_add,cost,cost,ih,
        show t+1+d=t+(d+1) by omega,Nat.add_assoc]

theorem spent {w x y : Word} {t : Nat} (h : line source w t=x++y) :
    cost w t x.length=(Fifo.scan (phase t) x).ones.count 1 := by
  induction x generalizing t y with
  | nil => rfl
  | cons b x ih =>
    have a : line source w (t+1)=x++(y++children (Fifo.scan (phase t) [b]).ones) := by
      have z := sweep (x:=[b]) (y:=x++y) h
      rw [List.append_assoc] at z
      exact z
    rw [List.length_cons,cost,ih a,oneAt,h,Fifo.scan,pre,←phase.add]
    cases b
    · simp
    simp [List.count_cons]
    split <;> omega

def pay : Tape → Tape → Nat
  | [],_ => 0
  | p::s,x => x.count 1+pay s (send p x).ones

theorem payJoin (s x y : Tape) :
    pay s (x++y)=pay s x + pay (act x s) y := by
  induction s generalizing x y with
  | nil => rfl
  | cons p s ih =>
    rw [pay,List.count_append,send.append,pre,ih,pay,act,pay]
    omega

theorem payThen (s t x : Tape) :
    pay (s++t) x=pay s x + pay t (below x s) := by
  induction s generalizing x with
  | nil => simp [pay,below]
  | cons p s ih =>
    rw [List.cons_append,pay,ih,pay,below,Nat.add_assoc]

theorem free {s : Tape} {d : Digit} (a : act [d] s=s) (z : pay s [d]=0) (n : Nat) :
    pay s (ticks d n)=0 := by
  induction n with
  | zero =>
    clear a z
    change pay s []=0
    induction s with
    | nil => rfl
    | cons p s ih =>
      rw [pay,send.nil]
      simp only [List.count_nil,Nat.zero_add]
      exact ih
  | succ n ih =>
    change pay s ([d]++ticks d n)=0
    rw [payJoin,a,z,ih]

theorem billed {w : Word} {d : Nat} {p q : Digit} {x s : Tape}
    (g : Fifo.read w (stamp w d)=⟨p,x⟩) (h : p::act x s=s++[q]) :
    cost w 0 (stamp w (d+s.length))=cost w 0 (stamp w d) + pay s x := by
  induction s generalizing d p x with
  | nil => rfl
  | cons a s ih =>
    rw [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [act] at h
    have y : Fifo.read w (stamp w (d+1))=send p x := by rw [stamp,generation,g];rfl
    have z := ih (x:=(send p x).ones) (p:=(send p x).write) y h
    have c := spent (w:=w) (t:=stamp w d) (y:=[]) (List.append_nil _).symm
    change cost w (stamp w d) _=(Fifo.read w (stamp w d)).ones.count 1 at c
    rw [g] at c
    rw [List.length_cons,show d+(s.length+1)=d+1+s.length by omega,z,
      stamp,joinCost,Nat.zero_add,c,pay,Nat.add_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
