import Rule30.BobbinTally

/-! The number of emitted cells changes by exactly five times the
net number of raised heads. This holds for arbitrary pages, with
no alphabet restriction away from the designated cells. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def out (q : Nat) (u : Word) := children (scan (phase q) u).ones
def size (u : Word) := (out 4 u).length

theorem next (q : Nat) (a : Bool) (u : Word) :
    out q (a::u)=(if a then Fifo.birth (phase q) else [])++out (q+1) u := by
  rw [out,out,scan,phase.add]
  cases a <;> rfl

variable {u a b x : Word} {p : Index} {j q i : Nat} {z y : Bool}

theorem one (e : phase (q+i)=2) (h : u[i]?=some z) (y : Bool) :
    (out q (u.set i y)).length+5*z.toNat=(out q u).length+5*y.toNat := by
  induction i generalizing q u with
  | zero =>
    cases u with
    | nil => contradiction
    | cons w u =>
      have g : w=z := Option.some.inj h
      rw [Nat.add_zero] at e
      change (out q (y::u)).length+_=_
      rw [next,next,e,g,List.length_append,List.length_append]
      cases y <;> cases z <;> simp [Fifo.birth,X] <;> omega
  | succ i ih =>
    cases u with
    | nil => contradiction
    | cons w u =>
      change (out q (w::u.set i y)).length+_=_
      rw [next,next,List.length_append,List.length_append]
      have z := ih (q:=q+1) (u:=u) (by rw [show q+1+i=q+i.succ by omega,e]) h
      omega

theorem shift (e : clean p) (g : marked u p a) (l : b.length=a.length) :
    size (patch u p b)+5*total a=size u+5*total b := by
  induction p generalizing u a b with
  | nil =>
    cases a with
    | nil => cases b <;> first | rfl | contradiction
    | cons => contradiction
  | cons i p ih =>
    cases a with
    | nil => contradiction
    | cons z a =>
      cases b with
      | nil => contradiction
      | cons y b =>
        obtain ⟨k,rfl⟩ := e.1
        have v : phase (4+(5*k+3))=2 := Fin.ext (show (4+(5*k+3))%5=2 by omega)
        have w := one v g.1 y
        have z := ih e.2.2 (keep g.2 e.2.1 y) (Nat.succ.inj l)
        rw [patch,total,total]
        unfold size at z ⊢
        omega

theorem edited {v : Word} (h : Maps u v) (p : Index) (b : Word) :
    Maps (patch u p b) (out 4 (patch u p b)) := by
  refine ⟨?_,rfl⟩
  change (scan (phase 4) u).write=4 ∧ _ at h
  change (scan (phase 4) (patch u p b)).write=4
  rw [scan.write,same,←scan.write]
  exact h.1

def writes (x : Word) (j : Nat) := follow (fun i => Write x (j+i) 2)
def reads (c : Port) (x y : Word) (j : Nat) := follow (fun i => Seen c x y (j+i) 2)

theorem writePage (e : phase j=4) (h : line source x j=u)
    (g : marked u p a) (z : clean p) : writes x j p a := by
  refine take g ?_
  intro i m y l
  obtain ⟨k,rfl⟩ := member z m
  exact Gate.readAt e h l

theorem observe {c : Port} {y : Word} (e : c.accept x=false)
    (g : writes (Weft.seed c.task x y) j p a) : reads c x y j p a := by
  exact take g (fun _ _ _ => observes c x y e)


end Rule30.ForwardLoom.Bobbin.Trit.Tally
