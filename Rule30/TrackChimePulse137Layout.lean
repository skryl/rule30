import Rule30.TrackChimePulse137Cells

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! The alignment block depends on length alone. At most two
extra high digits fix the twelve-place literal header residue. -/

def R (r : Nat) := 2^r
def fits (n r : Nat) := 9864*n+3190<R r
def sig (n r : Nat) := (n+5-R r%3)%3
def align (n r : Nat) := List.replicate (sig n r) true
def before (n r : Nat) := 274*R r-2982-9864*n-138*sig n r
def after (r : Nat) := 273*R r-70
def ender (n r : Nat) := align n r ++ Z (before n r) ++ [true] ++ Z (after r)
def input (v : Word) (r : Nat) := blocks v ++ spread (ender v.length r)
def noise (v : Word) (r : Nat) := plates v ++ write (align v.length r)
def stem (v : Word) (r : Nat) := false :: (noise v r ++ Z (before v.length r))
def tape (v : Word) (r : Nat) := stem v r ++ bank ++ Z (after r)
def target (v : Word) (r : Nat) := 274*R r+137*pop v
def amount (v : Word) (r : Nat) := 547*R r+137*pop v

theorem choose (n : Nat) :
    ∃r,fits n r ∧ R r≤19728*n+6380 := by
  suffices ∀M : Nat,9864*n+3190<2^M → ∃r,fits n r ∧ R r≤19728*n+6380 from
    this (9864*n+3190) Nat.lt_two_pow_self
  intro M
  induction M with
  | zero => intro h;omega
  | succ M ih =>
    intro h
    by_cases t : 9864*n+3190<2^M
    · exact ih t
    exact ⟨M+1,h,by rw [R,Nat.pow_succ];omega⟩

theorem short (n r : Nat) : sig n r≤2 := by unfold sig;omega

variable (v : Word) (r : Nat)

theorem bound (h : fits v.length r) : 137*pop v<R r := by
  have := FanIn.population v
  unfold fits at h
  omega

theorem width (h : fits v.length r) :
    (input v r).length+12059+38908*v.length+548*sig v.length r=2188*R r := by
  rw [input,List.length_append,block_size,Rally.spread_size,ender,List.length_append,
    List.length_append,List.length_append,align,List.length_replicate,Z_length,Z_length,
    show [true].length=1 by rfl]
  have := short v.length r
  unfold fits at h
  unfold before after
  omega

theorem linear (n : Nat) :
    ∃r,fits n r ∧ ∀w : Word,w.length=n → (input w r).length≤43170000*n+14000000 := by
  obtain ⟨s,g,l⟩ := choose n
  refine ⟨s,g,?_⟩
  intro w e
  have := width w s (by rw [e];exact g)
  omega

theorem pad (h : fits v.length r) : TrackUniform.pad (input v r)=1 := by
  rw [TrackUniform.pad]
  have := width v r h
  unfold sig at this
  omega

theorem first : M.state (false,input v r) 2=(false,tape v r) := by
  have l : (input v r).length%4=1 := by
    rw [input,List.length_append,block_size,Rally.spread_size];omega
  have q : sel (input v r)=sel (blocks v) ++ ender v.length r := by
    rw [input,Rally.sel_append _ _ (by rw [block_size];omega),Rally.spread_sel]
  rw [M,Latch.selected P _ 0 l]
  change (false,[false] ++ write (sel (input v r)))=_
  rw [q,ender,split,split,split,split,zeros,zeros,show write [true]=bank from rfl,
    tape,stem,noise,plates]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

end Rule30.TrackChime.Pulse137
