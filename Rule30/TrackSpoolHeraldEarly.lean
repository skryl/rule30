import Rule30.TrackSpoolHeraldWindow
import Rule30.DoubleRelayBobbinTrackFixedVolume

/-!
The early window can be witnessed with a large certified lead.
For the fixed interpreter the residual tape bound alone exceeds
seven billion source bits. No part of the observer measures that
length. The lower bound applies to a witness, not to every match.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
open Weave.Counter (Safe)
set_option Elab.async false
set_option maxHeartbeats 900000

def Early {p : CTS.Program} (x : CTS.Config p) (n : Nat) :=
  ∃t,WindowAt x t ∧ n≤(iterateSource CTS.next x t).tape.length

theorem prepend {p : CTS.Program} {x y : CTS.Config p} {m n : Nat}
    (e : iterateSource CTS.next x m=y) (h : Early y n) : Early x n := by
  obtain ⟨t,q,g⟩ := h
  refine ⟨m+t,?_,?_⟩
  · rwa [WindowAt,Code.plus,e]
  rwa [Code.plus,e]

theorem removeLast {v : Word} {k : Nat} (p : 0<k)
    (l : v.length=4*k+1) (a : v[0]?=some true)
    (b : v[2]?=some false) (z : v[4*k]?=some false) :
    ∃r t,v=r++[false] ∧ r.length=4*k ∧ thin r=true::false::t := by
  let r := v.take (4*k)
  have eq : v=r++[false] := by
    have d := List.take_succ (l:=v) (i:=4*k)
    rw [List.take_of_length_le (by omega),z] at d
    exact d
  have h : (thin r)[0]?=some true := by
    rw [thin_at,show 2*0=0 from rfl,List.getElem?_take,if_pos (by omega),a]
  have j : (thin r)[1]?=some false := by
    rw [thin_at,show 2*1=2 from rfl,List.getElem?_take,if_pos (by omega),b]
  obtain ⟨s,e⟩ := List.head?_eq_some_iff.mp ((List.head?_eq_getElem? (l:=thin r)).trans h)
  rw [e,List.getElem?_cons_succ] at j
  obtain ⟨t,g⟩ := List.head?_eq_some_iff.mp ((List.head?_eq_getElem? (l:=s)).trans j)
  exact ⟨r,t,eq,by rw [List.length_take,l];omega,by rw [e,g]⟩

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

def lead := 10+16*(7*a.capacity c)

include ne

theorem stopping (g : Ready c w) (f : Frames a c w u) (j : kind c w=.halt) :
    Early (cfg (a.program c) false u) (lead a c) := by
  obtain ⟨k,v,b,r,l,x,y,z⟩ := lastLow a c ne g f j
  obtain ⟨s,t,rfl,d,p⟩ := removeLast (by have := a.capacity_pos c;omega) l x y z
  have q := Weave.Machine.reached (Track.machine (a.program c)) (false,u) a.h
  rw [r] at q
  apply prepend q
  obtain ⟨j,h⟩ := early (a.program c) s t k d p
  exact ⟨_,j,Nat.le_trans (by unfold lead;omega) (Nat.le_of_eq h.symm)⟩

theorem witness (safe : Safe c w) (f : Frames a c w u)
    (h : Halts (Track.step c) (·=[]) w) :
    Early (cfg (a.program c) false u) (lead a c) := by
  obtain ⟨n,z⟩ := h
  induction n generalizing w u with
  | zero => exact False.elim (awake a c f z)
  | succ n ih =>
    have g : Ready c w := safe 0 (awake a c f)
    obtain ⟨k,_,q⟩ := transition a c ne g f (s:=clear) (by decide)
    split at q
    next j => exact stopping a c ne g f j
    obtain ⟨_,v,l,t⟩ := q
    exact prepend t (ih (fun i => safe (i+1)) l z)

theorem early_iff (safe : Safe c w) (f : Frames a c w u) :
    (∃t,WindowAt (cfg (a.program c) false u) t) ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨t,h⟩
    exact sound a c ne safe f (s:=clear) (by decide) (reports _ _ h)
  intro h
  obtain ⟨t,q,_⟩ := witness a c ne safe f h
  exact ⟨t,q⟩

omit ne in
theorem Fixed.early_window {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    let x := Fixed.seed (Universal.number p s)
    ((∃t,WindowAt x t) ↔ Halts (Two.step p) (Two.stopped p) s) ∧
    (Halts (Two.step p) (Two.stopped p) s → Early x 7516192778) := by
  let t := Track.Fixed.start (Universal.number p s)
  let d := Weave.Counter.Small.machine Universal.program
  let b := Weave.Counter.Small.symbols Universal.size
  have f : Frames b d (Weave.Counter.Small.input t) (Fixed.word (Universal.number p s)) :=
    load b d (Weave.Counter.Small.present t)
  obtain ⟨safe,g⟩ := Weave.Counter.Small.correct Universal.program t
  have m := g.trans (Universal.fixed p s)
  refine ⟨(early_iff b d (Weave.Counter.Small.nonempty _) safe f).trans m,?_⟩
  intro h
  obtain ⟨i,q,l⟩ := witness b d (Weave.Counter.Small.nonempty _) safe f (m.mpr h)
  refine ⟨i,q,Nat.le_trans ?_ l⟩
  have r : 2^26≤b.capacity d := Track.Fixed.capacity_min
  unfold lead
  omega

end Rule30.TrackSpool.Herald
