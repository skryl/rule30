import Rule30.BobbinLogicPendulumResult
import Rule30.ForwardLoomBobbinSuffix

/-! Store an arbitrary word in residue 0 and one of the two
alternating residues 1 and 2. During a hold, both choices leave
the surrounding write cursor unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word)
open Action (act below)
open Drift (Sends)
set_option Elab.async false

def marker : Tape := [3,4]

def digit (t : Nat) (b : Bool) : Digit := if b then 0 else if t%2=0 then 2 else 1

def data (t : Nat) (u : Word) := u.map (digit t)

def state (r : Tape) (t : Nat) (u : Word) : State := ⟨1,r++data t u++marker⟩

def Armed (r : Tape) (t : Nat) (d : Digit) (v : Tape) :=
  Sends (List.replicate (t+1) 1) r (List.replicate t 0++[d]) v

def timer (t : Nat) := Recover.code (List.replicate (t+1) 1) (List.replicate t 0++[2]) []

theorem armed (t : Nat) : Armed (timer t) t 2 [] :=
  Recover.realizes _ _ _ (by simp)

theorem timer.length (t : Nat) : (timer t).length≤60*((t+2)/2)^3 := by
  have z (s u : Tape) (n : Nat) (g : s.length=n+1) (l : s.length=u.length) :
      (Recover.code s u []).length≤60*((n+2)/2)^3 := by
    have p := Recover.cost s u [] l
    rw [g,List.length_nil,Nat.mul_zero,Nat.add_zero] at p
    exact p
  rw [timer]
  exact z _ _ _ List.length_replicate (by simp)

theorem digit.step (t : Nat) (b : Bool) :
    next 0 (digit (t+1) b)=0 ∧ put 0 (digit (t+1) b)=[digit t b] := by
  cases b
  · have c : t%2=0 ∨ t%2=1 := by omega
    unfold digit
    rcases c with c|c
    · rw [c,show (t+1)%2=1 by omega];exact ⟨rfl,rfl⟩
    rw [c,show (t+1)%2=0 by omega];exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem hold (t : Nat) (u : Word) : send 0 (data (t+1) u)=⟨0,data t u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [data,data,List.map_cons,List.map_cons,send.cons,
      (digit.step t b).1,(digit.step t b).2,←data,ih]
    rfl

theorem release (u : Word) : send 2 (data 0 u)=⟨2,middle u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [data,List.map_cons,send.cons,←data,middle,List.map_cons]
    rw [(show ∀c : Bool,next 2 (digit 0 c)=2 by decide) b,ih]
    cases b <;> rfl

variable {r v : Tape} {t : Nat} {d : Digit}

theorem Armed.first (h : Armed r 0 d v) : send 1 r=⟨d,v⟩ := by
  have a : (send 1 r).write=d := (List.cons.inj h.1).1
  have b : (send 1 r).ones=v := h.2
  exact (show ∀s : State,s.write=d → s.ones=v → s=⟨d,v⟩ from
    fun ⟨_,_⟩ p q => by simp only at p q;rw [←p,←q]) _ a b

theorem Armed.next (h : Armed r (t+1) d v) :
    (send 1 r).write=0 ∧ Armed (send 1 r).ones t d v := by
  unfold Armed Sends at h
  rw [List.replicate_succ,List.replicate_succ (n:=t) (a:=(0:Digit)),
    List.cons_append,act,below,List.cons.injEq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem Armed.step (h : Armed r (t+1) d v) (u : Word) :
    turn (state r (t+1) u)=state (send 1 r).ones t u := by
  change send 1 (r++data (t+1) u++marker)=_
  rw [List.append_assoc,send.append,h.next.1,send.append,hold,
    show (⟨0,data t u⟩ : State).write=0 by rfl,
    show send 0 marker=⟨1,marker⟩ by decide]
  simp only [state,pre,List.append_assoc]

theorem Armed.fire (h : Armed r 0 2 v) (u : Word) :
    turn (state r 0 u)=⟨3,v++middle u++[0,1]⟩ := by
  change send 1 (r++data 0 u++marker)=_
  rw [List.append_assoc,send.append,h.first,send.append,release,
    show (⟨2,middle u⟩ : State).write=2 by rfl,
    show send 2 marker=⟨3,[0,1]⟩ by decide]
  simp only [pre,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
