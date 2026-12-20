import Rule30.TrackSpoolDuoStrikeImage

/-! Each actual first-word high is causally upstream of the
second command bit. Flip that single displayed cell, then run
ordinary Rule 30 until exactly the second display date. The
selected strip is unchanged and the second bit is inverted.
An edited row need not be the encoding of a valid controller. -/
namespace Rule30.TrackSpool.Duo.Strike
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 180000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def replay (x : Row) (z : Int) (n p : Nat) :=
  let t := time a c n 1
  run (Quad.Cut.edit x t z p) (time a c n 2-t)

theorem a1 (n : Nat) : time a c n 1=Quad.Cut.age true (extent a c n+1) := by
  simp only [time,base,Quad.Cut.age,↓reduceIte]
theorem a2 (n : Nat) : time a c n 2=base a c n 2 := by
  simp only [time,show ¬(2:Nat)=1 by decide,↓reduceIte,Nat.add_zero]
theorem a3 (n : Nat) : base a c n 2=Quad.date (extent a c n+1+1) := by
  rw [base, Nat.add_assoc _ 1 1]

theorem correctTime (x : Row) (z : Int) (v : List (Sym α)) (g : Bool) (r : Nat) :
    replay a c x z v.length ((header a c g v).length+r)=altered a c g x z v r := by
  let e := extent a c v.length+1
  have h : time a c v.length 2-time a c v.length 1=Quad.Cut.wait true e := by
    rw [a2,a3,a1,←timing,Nat.add_sub_cancel_left]
  simp only [replay,h]
  simp only [a1,altered,edited,e]

variable {a c} {v : List (Sym α)} {s : Sym α} {i : Nat}
  {x : Row} {z : Int} {w : List α}

theorem causal (d : Installed a c x z (s::v)) (h : Packed true w (s::v)) (j : s≠.junk)
    (p : (observed a c x z (s::v).length 1)[i]?=some true) :
    let V := s::v
    let n := V.length
    let m := mode c w V
    let t := time a c n 1
    let y := run x (time a c n 2)
    ∃r,HighAt a c m V i r ∧
      let k := (header a c m.broadcast V).length+r
      let y' := replay a c x z n k
      run x t (z-↑k+↑t)=true ∧
      branchBit a c y' z n=branchBit a c y z n ∧
      answer a c y' z n=(!answer a c y z n) := by
  obtain ⟨r,e⟩ := reconstructed d h j p
  obtain ⟨u,k,l⟩ := lit d e
  refine ⟨r,e,?_⟩
  dsimp only
  rw [correctTime]
  rw [a2]
  exact ⟨u,stays d k l,changes d (selected d h j) k l⟩

theorem broadcast (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (d : Installed a c x z (s::v)) (h : Packed true w (s::v)) (j : s≠.junk)
    (e : Ready c w) (l : Track.kind c w≠.halt) (e' : Ready c (Track.step c w))
    (f : Track.kind c (Track.step c w)=.broadcast) :
    answer a c (run x (time a c (s::v).length 2)) z (s::v).length=
      (Track.step c w).any c.flag := by
  simp only [answer,a2,lateMode (d.active 2) h j,liveMode (d.active 2) h j e]
  exact Duo.broadcast (fresh a c ne h e l).1 (fun x a => (e'.2.1 x a).trans f) (e'.2.2.2 f)

end Rule30.TrackSpool.Duo.Strike
