import Rule30.DoubleRelayBobbinTrackOriginAppearance

/-! A delayed but unambiguous origin checksum between any two proposed terminal snapshots. No ordinal, time offset, initial width, input or earlier history enters the decoder. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

abbrev Samples := List (Bool × Bool)

def clip (x : Row) (n : Nat) : Samples :=
  List.ofFn fun i : Fin n => record x i.val

def signal (r : Samples) : Stream := fun i => r[i]?.getD (false,false)

def elapsedOf (r : Samples) := measure (signal r) (r.length-1)

def rankOf (p : CTS.Program) (r : Samples) :=
  index (elapsedOf r/(Queue.panel p).P)

def priorOf (p : CTS.Program) (r : Samples) :=
  prior (elapsedOf r/(Queue.panel p).P)

/-- Input is just a finite string of three possible readings (00,
01 or 11) and the fixed program and proposed terminal word. -/
def checksum (p : CTS.Program) (v : Word) (r : Samples) : Nat × Nat × Word :=
  let n := rankOf p r
  let s := elapsedOf r
  (s,n,decode p (age p v n-s))

def sample (p : CTS.Program) (w : Word) (s len : Nat) :=
  clip (run (ready p w) s) len

variable {p : CTS.Program} {w u v : Word} {n m s t len : Nat}

theorem sampled (l : s<len) : elapsedOf (sample p w s len)=s := by
  have d : (sample p w s len).length=len := List.length_ofFn
  have h : ∀i≤len-1,signal (sample p w s len) i=record (run (ready p w) s) i := by
    intro i a
    rw [signal,List.getElem?_eq_getElem (by omega)]
    simp only [sample,clip,List.getElem_ofFn,Option.getD_some]
  rw [elapsedOf,d,finite h,elapsed (by omega)]

theorem initial_segment (a : Appears p w v n s) (l : s<len) :
    rankOf p (sample p w s len)=n ∧ priorOf p (sample p w s len)=w.take n := by
  rw [rankOf,priorOf,sampled l]
  exact a.strobes.read

theorem exact (a : Appears p w v n s) (l : s<len) :
    checksum p v (sample p w s len)=(s,n,w) := by
  have u := date_iff.mp a
  simp only [checksum,(initial_segment a l).1,sampled l,←u,Nat.add_sub_cancel,recovered]

theorem interval (a : Appears p w v n s) (b : Appears p w v m t) (l : s<t) :
    checksum p v (sample p w s (t-s))=(s,n,w) :=
  exact a (by have := (room a b l).2;omega)

/-- Even the first seventh, rounding up, suffices. -/
theorem early (a : Appears p w v n s) (b : Appears p w v m t) (l : s<t) :
    checksum p v (sample p w s ((t-s+6)/7))=(s,n,w) :=
  exact a (by have := (room a b l).2;omega)

theorem distinct (a : Appears p w v n s) (b : Appears p u v m t)
    (g : w≠u) (l : s<len) (h : t<len) :
    sample p w s len≠sample p u t len := by
  intro e
  have f := exact a l
  rw [e,exact b h] at f
  exact g (congrArg (fun z : Nat × Nat × Word => z.2.2) f).symm

end Rule30.DoubleRelay.Bobbin.Track.Origin
