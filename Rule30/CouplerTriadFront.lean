import Rule30.CouplerTriad

/-! Each departure is already a committed first disagreement.
Its position term cancels its TrackFront weight. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {x : Row} {q a b i : Int} {t : Nat}

theorem aligned (e : (q+a)%143=86) (h : Field x q b)
    (r : a+3≤b) : Clear x a := by
  have y (u : Int) (l : 0≤u) (w : u<3) : x (a+u)=bit (86+u) := by
    rw [h _ (by omega)]
    apply same;omega
  have p := y 0 (by decide) (by decide)
  rw [Int.add_zero] at p
  unfold Clear
  rw [word,word,word,word,show a+1+1=a+2 by omega,p,
    y 1 (by decide) (by decide),y 2 (by decide) (by decide)]
  rfl

private theorem weight : ∀j : Fin 3,∀u v w : Bool,
    TrackFront.cost (86+↑j.val) u v w=26+2*j.val := by decide +kernel

theorem commit (h : Ready x a) (c : ¬Clear x a) (e : (q+a)%143=86) :
    ∃b,a≤b ∧ b≤a+2 ∧ Spot x q b ∧ mark x q b=26+2*(b-a) := by
  have y : Field x q a := by
    intro i l;rw [h _ l];apply same;omega
  rcases locate y 3 with r|⟨b,l,s⟩
  · exact False.elim (c (aligned e r (by omega)))
  have g : b≤a+2 := by
    apply Classical.byContradiction
    intro z
    exact c (aligned e (field s.1) (by omega))
  refine ⟨b,l,g,s,?_⟩
  let j : Fin 3 := ⟨(b-a).toNat,by omega⟩
  have d : (↑j.val:Int)=b-a := by dsimp only [j];omega
  rw [TrackFront.mark,TrackFront.rate]
  have w := weight j (x (b+1)) (x (b+2)) (x (b+3))
  have v : TrackFront.cost (q+b) (x (b+1)) (x (b+2)) (x (b+3))=26+2*j.val := by
    unfold TrackFront.cost at w ⊢
    rwa [show (q+b)%143=(86+↑j.val)%143 by omega]
  rw [v];omega

theorem initial (h : Ready x a) (d : ¬Clear (run x t) a)
    (e : t%11=0) : ∃b,a≤b ∧ Spot x (86-a) b := by
  have y : Field x (86-a) a := by
    intro i l;rw [h _ l];congr 1;omega
  rcases locate y (t+3) with r|g
  · apply False.elim
    apply d
    apply aligned (q:=86-a+39*↑t) (b:=a+3) (by omega) _ (by omega)
    intro i v
    rw [r.base.below _ _ (by omega)]
    congr 1;omega
  exact g

end Rule30.Coupler.Triad
