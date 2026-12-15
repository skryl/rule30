import Rule30.TwoRenewBinaryRewrite
import Rule30.TwoFiveHandoff
import Rule30.TwoReachRaceStation

/-!
Insert an unshifted signed register into any packet computation
whose prefix ends at one of two packets. Any later device may
consult the result, including the distinction between zero by
subtraction and zero by saturation.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

structure Deck where
  pre : Device
  entry : State
  post : Device

namespace Deck

def line (p : Deck) (d : Bool) (w : Word) := (p.pre.seq (issue d w)).seq p.post
def turn (p : Deck) (k : Nat) := p.pre.cost+3+7*(k+1)
def size (p : Deck) (k : Nat) := Handoff.span (p.turn k) p.post+Handoff.delay (p.turn k) p.post
def origin (p : Deck) (k : Nat) : Int := 6*p.size k
def date (p : Deck) (k : Nat) := Handoff.date (p.turn k) p.post

def input (p : Deck) (d : Bool) (w : Word) :=
  Reach.Race.Station.encode (p.line d w) p.entry

def seed (p : Deck) (d : Bool) (w : Word) :=
  (p.line d w).seed (Handoff.delay (p.turn w.length) p.post) p.entry

def board (p : Deck) (d : Bool) (w : Word) :=
  Handoff.board (p.turn w.length) p.post (p.seed d w)

def port (p : Deck) (d : Bool) (w : Word) := frame (p.seed d w) p.pre.cost
def continuation (p : Deck) (k : Nat) :=
  Dense.load p.post.tape (Handoff.endTape (p.turn k) p.post)

def Valid (p : Deck) (c : Bool) := p.pre.action p.entry=sign c

theorem turns (p : Deck) (d : Bool) (w : Word) :
    (p.line d w).turns=Handoff.span (p.turn w.length) p.post := by
  unfold line Handoff.span turn Device.turns
  rw [Device.cost_seq,Device.cost_seq,duration]
  omega

theorem installed (p : Deck) (d : Bool) (w : Word) :
    (p.input d w).row []=p.board d w := by
  rw [input,Reach.Race.Station.built,Device.board,Device.placed,Device.delay,p.turns]
  rfl

theorem budget (p : Deck) (d : Bool) (w : Word) :
    (p.input d w).start []= -66*↑(p.size w.length) ∧
    ((p.input d w).data []).length=72*p.size w.length+8 ∧
    p.size w.length=2049*(p.pre.cost+3+7*(w.length+1)+p.post.cost+106) := by
  simp only [input,Reach.Race.Station.encode,Feedback.patch,List.length_ofFn,
    Reach.Race.Station.size,Device.delay,p.turns]
  unfold size Handoff.delay Handoff.span turn Device.turns
  omega

theorem observe (p : Deck) (d : Bool) (w : Word) (j : Int) :
    p.port d w j=run (p.board d w) (13*p.pre.cost) (p.origin w.length+j-6*p.pre.cost) := by
  unfold board Handoff.board Wall.place port frame origin size
  rw [translate]
  congr 1
  omega

variable {p : Deck} {c : Bool}

theorem Valid.active (h : p.Valid c) (d : Bool) (w : Word) :
    Active (p.port d w) (p.continuation w.length) d w c := by
  have r := (Device.start (p.line d w) (Handoff.delay (p.turn w.length) p.post) p.entry).split.1
  have t := (Device.Live.split (d:=p.pre) (e:=issue d w) r).2
  rw [show p.pre.action p.entry=sign c from h] at t
  exact t

theorem Valid.end_live (h : p.Valid c) (d : Bool) (w : Word) :
    p.post.Live (frame (p.seed d w) (p.turn w.length)) (Handoff.endTape (p.turn w.length) p.post)
      (label (outcome d w c)) := by
  have r := (h.active d w).sent
  rw [exit,port,←frame_add,←frame_add] at r
  rw [←Nat.add_assoc p.pre.cost 3] at r
  exact r

theorem Valid.report (h : p.Valid c) (d : Bool) (w : Word) (t : Nat) :
    detector.fires (run ((p.input d w).row []) t) ↔
      t=p.date w.length ∧ p.post.action (label (outcome d w c))=0 := by
  rw [installed]
  exact Handoff.pulse (h.end_live d w) t

end Deck
end Rule30.Two.Renewal.Binary
