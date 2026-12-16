import Rule30.CouplerCellWait

/-! On an ordinary orbit a second control bit changes the next input
or vetoes the earliest possible release. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}

variable {u v : Bool}

theorem program (r : Base x a 2) (p : word x a 18=slot u v) : Loaded x a := by
  refine ⟨r,?_⟩
  rw [←Port.shrink x a 18 10 (by decide),p]
  cases u <;> cases v <;> decide

theorem pins (p : word x a 18=slot u v) : x (a+10)=u ∧ x (a+15)=v := by
  have f := word_bit x a (show 10<18 by decide)
  have g := word_bit x a (show 15<18 by decide)
  rw [p] at f g
  cases u <;> cases v <;> exact ⟨f.symm.trans (by decide),g.symm.trans (by decide)⟩

theorem fresh (r : Base x a 2) (p : word x a 18=slot false v) :
    Loaded (run x 22) a ∧ run x 22 (a+10)=v := by
  have y := transfer (by decide) (by decide) (by decide) (feed v) r p
  refine ⟨(reload (program r p) (pins p).1).2,?_⟩
  have g := word_bit (run x 22) a (show 10<11 by decide)
  rw [y.2] at g
  cases v <;> exact g.symm.trans (by decide)

theorem firstTest (r : Base x a 2) (p : word x a 18=slot u v) :
    FirstLow x a 4 ↔ u=true ∧ v=false := by
  have h := program r p
  have q := (transfer (by decide) (by decide) (by decide) (release u v) r p).2
  have b : ∀j<4,¬Low x a j := fun j e => minimum h e
  rw [FirstLow,and_iff_left b,show 4=2+2 by decide,Lead.warning (armed h) b]
  rw [Lead.Warning,show 11*(2+1)=33 by decide]
  generalize e : run x 33=y at *
  have c := crop y a 10
  rw [q] at c
  have z := short y a 11
  change word y a 11%1024=_ at c
  change word y a 11<2048 at z
  cases u <;> cases v <;> simp [Lead.late] at c ⊢ <;> omega

set_option exponentiation.threshold 1200000 in
set_option maxHeartbeats 8000000 in
theorem hit : Maps 33 17 0x1f48a 6 54 := by decide +kernel

theorem alert (h : Loaded x a) (s : Sleep x a k)
    (p : word (run x (22*k+11)) a 17=0x1f48a) :
    FirstLow x a (2*k+4) ∧ run x (22*k) (a+10)=true := by
  have g := iterate h s
  rw [run_add] at p
  have y := rearm (armed g) (by
    have z := word_bit (run x (22*k)) a (show 3<10 by decide)
    rw [g.2] at z
    exact z.symm.trans (by decide))
  have v := (transfer (by decide) (by decide) (by decide) hit y.1.1 p).2
  rw [←run_add,←run_add,show 22*k+11+33=11*(2*k+4) by omega] at v
  have b := word_bit (run x (11*(2*k+4))) a (show 3<6 by decide)
  rw [v] at b
  have f : Low x a (2*k+4) := b.symm.trans (by decide)
  refine ⟨⟨f,fun j e => protectedTime h s e⟩,?_⟩
  cases z : run x (22*k) (a+10) with
  | true => rfl
  | false =>
    have w : Sleep x a (k+1) := by
      intro j l
      by_cases e : j=k
      · subst j;exact z
      exact s j (by omega)
    exact False.elim (protectedTime h w (by omega) f)

theorem wire (h : Loaded x a) (s : Sleep x a k)
    (p : word (run x (22*k+11)) a 17=0x1f48a)
    (r : i+14≤a) (l : (2-a+i)%13=1) :
    ∃t : Nat,↑t=22*↑k+2*(a-i)+51 ∧ First x i t ∧ live (run x t) i := by
  obtain ⟨t,d,y⟩ := timed (armed h) r l (alert h s p).1
  exact ⟨t,by omega,y⟩

end Rule30.Coupler.Wicket.Cell
