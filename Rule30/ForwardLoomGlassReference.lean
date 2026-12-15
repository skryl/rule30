import Rule30.ForwardLoomGlassCode

/-! Read the evolving physical row against a single fixed reference,
without passing the initial word or its launch rank to the reader.
The completeness guarantee is limited by the physical width. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock raw precision shape)
open Rotor.Front.Pair.Compass.Queue (launch cost)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open Ruler (frame)

variable (p : Program) (f : Rule) (n : Nat) (w : Word)

def ref := (panel p f n).c
def observed (t : Nat) := frame ((code p f n).row w) ((ref p f n).P*t)

theorem zero : (ref p f n).E=0 := ((root p).header f (n+1)).E

theorem literal : (ref p f n).Loaded p :=
  (((root p).header f (n+1)).table (Int.le_refl _) _).trans (Focus.literal p)

theorem viewed (t : Nat) (i : Int) (l : left p f n≤i) :
    observed p f n w t i=(ref p f n).row (launch 0 w+t) i := by
  rw [observed,encoded,Clock.add]
  exact Ruler.same ((panel p f n).upper n _) _ _ l

theorem saved (t : Nat) :
    let c := ref p f n
    c.table (shape p).sum (observed p f n w t)=raw p := by
  let c := ref p f n
  have g : left p f n≤c.d := (panel p f n).height n
  apply Eq.trans _ (c.rawRead (literal p f n) (launch 0 w+t))
  unfold Clock.table
  congr 1
  funext i
  dsimp only [c] at g
  exact Ruler.same (viewed p f n w t) _ _ (by omega)

theorem agrees (t j : Nat) (v : Word) (l : precision j v≤3*n+1) :
    let c := ref p f n
    c.parse (observed p f n w t) j v=c.parse (c.row (launch 0 w+t)) j v := by
  let c := ref p f n
  have d : left p f n≤c.tap (precision j v) := by
    change c.tap (3*n+1)-2≤_
    rcases Nat.lt_or_eq_of_le l with h|h
    · have := c.decreasing h;omega
    rw [h];omega
  apply Bool.eq_iff_iff.mpr
  rw [Clock.parse,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro b
  dsimp only [c] at d
  rw [viewed p f n w t i (by omega)]

theorem visible (u : Word) (t j : Nat) (h : launch 0 w+t=launch j u)
    (a : Nat) (v : Word) (l : precision a v≤3*n+1) :
    (ref p f n).parse (observed p f n w t) a v=true ↔ a=j ∧ v=u := by
  rw [agrees p f n w t a v l]
  exact (ref p f n).parsed (n:=launch 0 w+t) (by rw [zero,Nat.zero_add,h]) a v

theorem distinct (v : Word) (l : v.length<n) :
    (code p f n).row w=(code p f n).row v ↔ w=v := by
  refine ⟨?_,fun e => by rw [e]⟩
  intro h
  have g := visible p f n w w 0 0 rfl 0 v (by unfold precision;omega)
  have b := visible p f n v v 0 0 rfl 0 v (by unfold precision;omega)
  have e : observed p f n w 0=observed p f n v 0 := by rw [observed,observed,h]
  rw [e] at g
  exact (g.mp (b.mpr ⟨rfl,rfl⟩)).2.symm

def Move (x : Row) (y : Nat) :=
  let c := ref p f n
  ∃j b v,precision j (b::v)≤3*n+1 ∧ c.parse x j (b::v)=true ∧
    y=c.rawWait (shape p) x j b v

theorem direct {b : Bool} {v : Word} {t j : Nat} (h : launch 0 w+t=launch j (b::v))
    (l : precision j (b::v)≤3*n+1) (y : Nat) :
    Move p f n (observed p f n w t) y ↔ y=cost p j b v := by
  have e := visible p f n w _ _ _ h
  have d : (ref p f n).rawWait (shape p) (observed p f n w t) j b v=cost p j b v := by
    rw [Clock.rawWait,saved,Rotor.Front.Pair.Compass.Queue.Fast.fetched]
    rfl
  constructor
  · rintro ⟨j',b',v',l',a,rfl⟩
    obtain ⟨rfl,k⟩ := (e _ _ l').mp a
    obtain ⟨rfl,rfl⟩ := List.cons.inj k
    exact d
  rintro rfl
  exact ⟨j,b,v,l,(e _ _ l).mpr ⟨rfl,rfl⟩,d.symm⟩

end Rule30.ForwardLoom.Glass
