import Rule30.CompassWinchLane

/-!
At a strict record with nominal rightward duration S, the coordinate
triple is S−h, h, 0. The real contact lag h bounds the number of
symbols just read without a separate count of those symbols.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch panel budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk AtLevel)
open ForwardLocal (probe)
open Trident (Bank Step)

def settled (d j h : Nat) := Trident.pack (Trestle.home d j h)

theorem shape (d j h : Nat) :
    settled d j h=⟨(Trestle.period d j:Int)-h,h,0,Trestle.tint j,false⟩ := rfl

variable {p : Program} {w : Word} {a b : Desk} {u : Bank} {k i : Nat}

theorem lagBound (g : Ready p w a) (f : AtLevel (launch 0 w+a.time) k)
    (q : probe (width p) a b i) : k≤2*b.lag+2 := by
  cases a with
  | mk t x n =>
    obtain ⟨r,l,y,v⟩ := g
    obtain ⟨m,e⟩ := f
    dsimp only at l y v e
    subst x
    obtain rfl := (ForwardLocal.probe_unique q (ForwardLocal.search l y e)).1
    change k≤2*ForwardLocal.lag ⟨t,r⟩+2
    have a := (panel p).geometry k
    have s : (panel p).source= -2 := rfl
    have z := ((panel p).e.bounds ((panel p).i+k)).1
    have j : r=(panel p).tap k := l.anchor e
    have d := a.2.1
    unfold Tally.Board.distance at d
    unfold ForwardLocal.lag ForwardDuet.distance
    simp only
    omega

theorem Good.contact (g : Good p w a u) (f : AtLevel (launch 0 w+a.time) k) :
    ∃ b, Step (width p) a u b (settled (width p) k b.lag) (2^k%7) ∧
      Ready p w b ∧ b.time=a.time+2^k ∧ b.lag<Trestle.period (width p) k ∧
      k≤2*b.lag+2 := by
  obtain ⟨_,⟨h,_,j,r,t,rfl⟩,_,rfl⟩ := g
  obtain ⟨b,q,l,e⟩ := (fast p w).obtainNext h f
  have v := (fast p w).early h f q
  have z : b.time=a.time+2^k := by omega
  obtain ⟨p',m⟩ := Trident.record q z v r (Trestle.divisor t f)
  refine ⟨b,⟨_,_,p',?_,?_,m⟩,l,z,v,lagBound h f q⟩
  · have := (ForwardLocal.travel q).1
    omega
  · rw [Trestle.period,←ForwardDuet.times,z]

end Rule30.Rotor.Front.Pair.Compass.Winch
