import Rule30.DoubleRelayBobbinTrackPostReach

/-! Find the first tick at which a finite dispatch disagrees with its
successor at the sensor. This only compares their initial bits. The same
answer works for the infinite installation and every later finite one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

def seek (x y : Row) (r : Nat) :=
  Odometer.first (fun i => decide (x (-884-↑i)≠y (-884-↑i))) r

theorem seek_spec {x y : Row} {r : Nat} (same : ∀j : Int,-884≤j → x j=y j)
    (diff : ∃t≤r,run x t (-884) ≠ run y t (-884)) :
    seek x y r≤r ∧ Rightmost x y (-884-↑(seek x y r)) := by
  let v := fun i : Nat => decide (x (-884-↑i)≠y (-884-↑i))
  let u := seek x y r
  have a : u≤r ∧ (∀i<u,v i=false) ∧ (v u=false → u=r) := Odometer.first_spec v r
  have b : ∀j : Int,-884-↑u<j → x j=y j := by
    intro j l
    by_cases m : -884≤j
    · exact same j m
    have e := a.2.1 (-884-j).toNat (by omega)
    unfold v at e
    rw [show (-884:Int)-↑(-884-j).toNat=j by omega] at e
    simpa using e
  refine ⟨a.1,?_,b⟩
  change x (-884-↑u) ≠ y (-884-↑u)
  intro e
  have f := a.2.2 (by simp [v,e])
  obtain ⟨t,l,g⟩ := diff
  apply g
  apply light_cone
  intro j c _
  by_cases m : j= -884-↑u
  · rwa [m]
  exact b j (by omega)

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def cutoff (n : Nat) :=
  seek (part h n).x (part h (n+1)).x ((log h (n+1)).date+145760)

theorem successor (n : Nat) : cutoff h n≤(log h (n+1)).date+145760 ∧
    Rightmost (part h n).x (part h (n+1)).x (-884-↑(cutoff h n)) := by
  have a := later h n
  have b := (log h n).before
  obtain ⟨g,l⟩ := armed h (n+1)
  exact seek_spec (fun j s=>a.2.2 j (by unfold Record.west;omega))
    (Bell.Clash.tight (launch h n) g l (by unfold Record.landing at b;omega))

theorem bounds (n : Nat) :
    (log h n).stop<cutoff h n ∧ -884-↑(cutoff h n)<edge h n ∧
    cutoff h n≤(log h (n+1)).date+145760 ∧
    cutoff h n+2000≤(log h (n+1)).receipt := by
  obtain ⟨a,b⟩ := successor h n
  have e : -884-↑(cutoff h n)<edge h n :=
    Int.lt_of_not_ge (fun g => b.1 (kept h n _ g))
  have f : -884-↑(cutoff h n)<(log h n).west :=
    Int.lt_of_not_ge (fun g => b.1 ((later h n).2.2 _ g))
  have l := (armed h (n+1)).2
  unfold Record.west at f
  exact ⟨by omega,e,a,by unfold Record.receipt;omega⟩

theorem frontier (n : Nat) :
    Rightmost (part h n).x (row h) (-884-↑(cutoff h n)) := by
  have e := (successor h n).2
  have b := (bounds h n).2.2.2
  have g := fixed h (n+1)
  have f : (log h (n+1)).west≤ -884-↑(cutoff h n) := by
    unfold Record.west Record.stop Record.landing;omega
  refine ⟨?_,fun j l=>(e.2 j l).trans (g j (by omega))⟩
  rw [←g _ f]
  exact e.1

theorem stage {n m : Nat} (l : n<m) :
    Rightmost (part h n).x (part h m).x (-884-↑(cutoff h n)) := by
  have e := frontier h n
  have b := (bounds h n).2.2.2
  have g := fixed h m
  have f : (log h m).west≤ -884-↑(cutoff h n) := by
    refine Int.le_trans (frozen h (n:=n+1) l).1 ?_
    unfold Record.west Record.stop Record.landing;omega
  refine ⟨?_,fun j z=>(e.2 j z).trans (g j (by omega)).symm⟩
  rw [g _ f]
  exact e.1

/-- At any fixed site at or east of the sensor the first difference
travels at exactly one site per tick. -/
theorem first (n d : Nat) :
    (∀t<cutoff h n+d,run (part h n).x t (-884+↑d)=run (row h) t (-884+↑d)) ∧
    run (part h n).x (cutoff h n+d) (-884+↑d)≠run (row h) (cutoff h n+d) (-884+↑d) := by
  have e := frontier h n
  refine ⟨fun t l=>(e.after t).2 _ (by omega),?_⟩
  have f := (e.after (cutoff h n+d)).1
  rwa [show (-884:Int)-↑(cutoff h n)+↑(cutoff h n+d)= -884+↑d by omega] at f

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
