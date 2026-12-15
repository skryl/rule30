import Rule30.CompassBellApertureSevenSoundPortEscortPatch

/-!
The repaired western half is the Canal field. Its incompatibility
with every dyadic moving period supplies a finite search bound for
all taps, even after reflection through the preparation interval.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Tide (address command crest pivot)
open ForwardLoom.Glass (Covers moved)
open Ruler (frame)

private def survey (x : Row) (d : Int) (s m : Nat) :=
  Odometer.first (fun r=>frame x s (d-↑r) ^^ x (d-↑r)) m

private theorem found {x : Row} {d : Int} {s t m : Nat}
    (l : ∀i≥d,frame x s i=x i)
    (h : frame (frame x t) s (d-↑m)≠frame x t (d-↑m)) :
    frame x s (d-↑(survey x d s m))≠x (d-↑(survey x d s m)) := by
  intro e
  obtain ⟨_,a,v⟩ := Odometer.first_spec (fun r : Nat =>frame x s (d-↑r) ^^ x (d-↑r)) m
  have g : survey x d s m=m := v (by unfold survey at e;rw [e,Bool.xor_self])
  rw [g] at e
  have f : ∀i≥d-↑m,frame x s i=x i := by
    intro i u
    by_cases z : d≤i
    · exact l i z
    by_cases w : i=d-↑m
    · rw [w];exact e
    have p := a (d-i).toNat (by change (d-i).toNat<survey x d s m;rw [g];omega)
    change (frame x s (d-↑(d-i).toNat) ^^ x (d-↑(d-i).toNat))=false at p
    rw [show d-↑(d-i).toNat=i by omega] at p
    exact (show ∀a b : Bool,(a^^b)=false → a=b by decide) _ _ p
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at h
  exact h (Ruler.same f _ _ (Int.le_refl _))

theorem Ready.medium {x : Row} {q : Int} {t : Nat} (h : Ready x q t) :
    Canal.Lower (frame x (t+139)) (q-401) 0 := by
  have u : Canal.Lower (frame x (t+139)) (q-196) 8 := by
    intro i
    rw [Ruler.add,frame,show q-196-↑i+↑(139:Nat)=q-57-↑i by omega]
    exact h.full.wall i
  have s := u.west.west.west.west.west
  rw [show q-196-41-41-41-41-41=q-401 by omega] at s
  exact s.phase (by decide)

structure Deck (r : Nat) where
  c : Clock
  power : c.P=2^r

def trigger (c : Clock) (i : Nat) := c.P*stamp i

namespace Deck
variable {r : Nat} (a : Deck r) (i : Nat)

def below (c : Clock) (i : Nat) := line c.x (pivot c i) (trigger c i)

theorem upper (j : Int) (l : pivot a.c i+1≤j) : below a.c i j=a.c.x j :=
  top _ _ _ _ l

theorem ready : Ready (below a.c i) (pivot a.c i) (trigger a.c i) :=
  fixedAt _ _ _

def push : Deck r where
  c := {
    x := below a.c i
    d := a.c.d
    P := a.c.P
    E := a.c.E
    H := by
      intro j l
      have := Tide.bound a.c i
      rw [Ruler.same (a.upper i) _ _ (by omega),a.upper i _ (by omega)]
      exact a.c.H _ l
    B := fun k => survey (below a.c i) a.c.d (a.c.P*2^k)
      (Canal.witness (pivot a.c i-401) a.c.d (2^(r+k)))
    L := by
      intro k
      have h := (a.ready i).medium.changed a.c.d (r+k)
      apply found (t:=trigger a.c i+139)
      · intro j l
        have := Tide.bound a.c i
        rw [Ruler.same (a.upper i) _ _ (by omega),a.upper i _ (by omega)]
        exact a.c.fixed _ _ l
      rw [show a.c.P*2^k=2^(r+k) by rw [a.power,Nat.pow_add]]
      exact h
  }
  power := a.power

theorem covers : Covers (a.push i).c a.c (pivot a.c i+1) :=
  ⟨rfl,rfl,rfl,a.upper i⟩

theorem stays : pivot (a.push i).c i=pivot a.c i := by
  apply Rightmost.unique ((a.push i).c.change (address i+1))
  have d := a.c.change (address i+1)
  constructor
  · have z : frame a.c.x (a.c.P*2^(address i+1)) (pivot a.c i)≠frame a.c.x 0 (pivot a.c i) := by
      rw [Ruler.origin]
      exact d.1
    have g := ForwardLoom.Glass.moved (a.upper i) z
    rw [Ruler.origin] at g
    exact g
  intro j l
  rw [(a.covers i).row _ _ (by omega),(a.covers i).x _ (by omega)]
  exact d.2 j l

theorem adjusted : Ready (a.push i).c.x (pivot (a.push i).c i) (trigger (a.push i).c i) := by
  rw [a.stays]
  exact a.ready i

end Deck
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
