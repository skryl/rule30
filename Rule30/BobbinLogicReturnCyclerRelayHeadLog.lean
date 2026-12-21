import Rule30.BobbinLogicReturnCyclerRelayHeadBell

/-! Chronological high labels. Shortening a transparent run deletes
commands while retaining the relative order of all other labels through
each remaining sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Action (act below)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 15000

def log (w : Word) (s : Nat) : Nat → Tape
  | 0 => []
  | d+1 => (if (line source w s).head?=some true then [phase s] else []) ++ log w (s+1) d

theorem logCount (w : Word) (s d : Nat) : (log w s d).count 1=cost w s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [log,cost,List.count_append,ih,oneAt]
    by_cases a : (line source w s).head?=some true
    · simp [a,List.count_cons]
    simp [a]

theorem logJoin (w : Word) (s d e : Nat) :
    log w s (d+e)=log w s d++log w (s+d) e := by
  induction d generalizing s with
  | zero => simp [log]
  | succ d ih =>
    rw [Nat.succ_add,log,log,ih,show s+1+d=s+(d+1) by omega,List.append_assoc]

theorem logPrefix {w x y : Word} {t : Nat} (h : line source w t=x++y) :
    log w t x.length=(Fifo.scan (phase t) x).ones := by
  induction x generalizing t y with
  | nil => rfl
  | cons b x ih =>
    have a : line source w (t+1)=x++(y++children (Fifo.scan (phase t) [b]).ones) := by
      have z := sweep (x:=[b]) (y:=x++y) h
      rw [List.append_assoc] at z
      exact z
    rw [List.length_cons,log,ih a,h,Fifo.scan,pre,←phase.add]
    cases b <;> rfl

def audit : Tape → Tape → Tape
  | [],_ => []
  | p::s,x => x++audit s (send p x).ones

theorem logged {w : Word} {d : Nat} {p q : Digit} {x s : Tape}
    (g : Fifo.read w (stamp w d)=⟨p,x⟩) (h : p::act x s=s++[q]) :
    log w 0 (stamp w (d+s.length))=log w 0 (stamp w d)++audit s x := by
  induction s generalizing d p x with
  | nil => exact (List.append_nil _).symm
  | cons a s ih =>
    rw [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [act] at h
    have y : Fifo.read w (stamp w (d+1))=send p x := by rw [stamp,generation,g];rfl
    have z := ih (x:=(send p x).ones) (p:=(send p x).write) y h
    have c := logPrefix (w:=w) (t:=stamp w d) (y:=[]) (List.append_nil _).symm
    change log w (stamp w d) _=(Fifo.read w (stamp w d)).ones at c
    rw [g] at c
    rw [List.length_cons,show d+(s.length+1)=d+1+s.length by omega,z,
      stamp,logJoin,Nat.zero_add,c,audit,List.append_assoc]

theorem part (u s : Tape) (i : Nat) :
    act u (s.take i)=(act u s).take i := by
  induction s generalizing u i with
  | nil => simp [act]
  | cons p s ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.take_succ_cons,act,act,List.take_succ_cons,ih]

structure Short (s u v : Tape) : Prop where
  same : act u s=act v s
  lower (i : Nat) : (below u (s.take i)).Sublist (below v (s.take i))

namespace Short
variable {s u v x y : Tape}

theorem refl (s u : Tape) : Short s u u := ⟨rfl,fun _ => .refl _⟩

theorem erase (g : act x s=s) : Short s [] x := by
  refine ⟨(Action.none s).trans g.symm,fun i => ?_⟩
  have z (a : Tape) : below [] a=[] := by
    induction a with
    | nil => rfl
    | cons d a ih => exact ih
  rw [z]
  exact List.nil_sublist _

theorem join {p : Tape} (a : Short s u v) (b : Short p x y)
    (e : act u s=p) : Short s (u++x) (v++y) := by
  refine ⟨by rw [Action.append,Action.append,←a.same,e,b.same],fun i => ?_⟩
  rw [Action.below.product,Action.below.product,part,part,←a.same,e]
  exact (a.lower i).append (b.lower i)

theorem fewer (g : act [0] s=s) (a b : Nat) (h : a≤b) :
    Short s (ticks 0 a) (ticks 0 b) := by
  have fixed (d : Nat) : act (ticks 0 d) s=s := by
    induction d with
    | zero => exact Action.none s
    | succ d ih =>
      change act ([0]++ticks 0 d) s=s
      rw [Action.append,g,ih]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have t := (refl s (ticks 0 a)).join (erase (fixed r)) (fixed a)
  rw [List.append_nil] at t
  rw [Reel.ticks_add]
  exact t

theorem trail (h : Short s u v) : (audit s u).Sublist (audit s v) := by
  induction s generalizing u v with
  | nil => exact .slnil
  | cons p s ih =>
    have g := h.same
    rw [act,act,List.cons.injEq] at g
    have f : Short s (send p u).ones (send p v).ones :=
      ⟨g.2,fun i => h.lower (i+1)⟩
    rw [audit,audit]
    exact (show u.Sublist v from h.lower 0).append (ih f)

end Short
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
