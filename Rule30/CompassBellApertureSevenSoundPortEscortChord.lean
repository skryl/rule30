import Rule30.CompassBellApertureSevenSoundPortEscortPosition

/-!
Three extra sites remove the need for a delay counter on real
packets. After the repair, wait for the first deviation. Look
again two ticks later. Another deviation certifies the single
terminal packet. Every following train gives a good sample.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare (Base interior)
open Tide (address command crest pivot)
open ForwardLoom.Glass (Covers above higher)
open Ruler (frame)

def longer (i : Nat) := Queue.launch (address i) (crest++[false])

def due (i P D k : Nat) := P*(if k=2 then longer i else stamp i)+(D+k)
def note (D k : Nat) := if k=2 then drive (D+k) else !(drive (D+k))

def print (x : Row) (u : Int) (i P D : Nat) : Nat → Row
  | 0 => x
  | k+1 => ForwardLoom.Glass.set (print x u i P D k) (u-↑(k+1:Nat))
      (due i P D (k+1)) (note D (k+1))

theorem keep (x : Row) (u : Int) (i P D n : Nat) (j : Int) (l : u≤j) :
    print x u i P D n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [print,above _ _ _ _ _ (by omega),ih]

theorem read (x : Row) (u : Int) (i P D n k : Nat) (l : 0<k) (h : k≤n) :
    frame (print x u i P D n) (due i P D k) (u-↑k)=note D k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : k=n+1
    · rw [print,z,ForwardLoom.Glass.fixed]
    rw [print,higher _ _ _ _ _ _ (by omega),ih (by omega)]

def tube (c : Clock) (i : Nat) := print c.x (endRay c i) i c.P (duration c i) 3
def Chord (c : Clock) (i : Nat) := ∀k,0<k → k≤3 →
  frame c.x (due i c.P (duration c i) k) (endRay c i-↑k)=note (duration c i) k
def Both (c : Clock) (i : Nat) := Installed c i ∧ Chord c i

theorem keepBoth {a b : Clock} {i : Nat} {q : Int} (h : Covers a b q)
    (l : q≤endRay b i-3) (d : Both b i) : Both a i := by
  refine ⟨save h (by omega) d.1,?_⟩
  intro k g f
  rw [sameDuration (i:=i) h (by omega),endAt (i:=i) h (by omega),h.P,
    Ruler.same h.x _ _ (by omega)]
  exact d.2 k g f

namespace Deck
variable {r : Nat} (a : Deck r) (i : Nat)

theorem base : Base (tube a.c i) (endRay a.c i-3) 47 := by
  intro j h
  unfold tube
  rw [print,ForwardLoom.Glass.set,if_pos (show j<endRay a.c i-↑(2+1:Nat) by omega)]
  rfl

theorem eastern (j : Int) (l : endRay a.c i≤j) : tube a.c i j=a.c.x j :=
  keep _ _ _ _ _ _ _ l

def tune : Deck r where
  c := {
    x := tube a.c i
    d := a.c.d
    P := a.c.P
    E := a.c.E
    H := by
      intro j l
      have := Tide.bound a.c i
      have := spaceFor a.c i
      rw [Ruler.same (a.eastern i) _ _ (by omega),a.eastern i _ (by omega)]
      exact a.c.H _ l
    B := fun k => (a.c.d-Queue.Flare.inspect (endRay a.c i-3) (2^(r+k))).toNat
    L := by
      intro k
      have := Tide.bound a.c i
      have := spaceFor a.c i
      have := interior (endRay a.c i-3) (2^(r+k))
      rw [a.power,←Nat.pow_add,
        show a.c.d-↑(a.c.d-Queue.Flare.inspect (endRay a.c i-3) (2^(r+k))).toNat=
          Queue.Flare.inspect (endRay a.c i-3) (2^(r+k)) by omega]
      exact (a.base i).changed _
  }
  power := a.power

theorem sealed : Covers (a.tune i).c a.c (endRay a.c i) :=
  ⟨rfl,rfl,rfl,a.eastern i⟩

theorem plays : Chord (a.tune i).c i := by
  intro k l u
  rw [sameDuration (i:=i) (a.sealed i) (Int.le_refl _),endAt (i:=i) (a.sealed i) (Int.le_refl _)]
  exact read a.c.x (endRay a.c i) i a.c.P (duration a.c i) 3 k l u

def add := (a.push i).tune i

theorem joined : Covers (a.add i).c a.c (pivot a.c i+1) := by
  apply ((a.push i).sealed i).trans (a.covers i)
  have := spaceFor (a.push i).c i
  rw [a.stays] at this
  omega

theorem both : Both (a.add i).c i :=
  ⟨save ((a.push i).sealed i) (Int.le_refl _) (a.installed i),(a.push i).plays i⟩

end Deck
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
