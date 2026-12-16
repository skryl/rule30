import Rule30.ForwardLoomSkeinLoad

/-! No startup instructions can fire the terminal detector. A raw
stream leading to the zero phase gives marks from the first closed
turn onward. Every other stream leads to perpetual silence. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly.Home.Nine
open Treadle (Stream Four empty station history)

def alert (w : Stream) (m t : Nat) := station (history empty w m)=1 ∧
  ∃k,t=356323*m+(stride*k+197544)

theorem enabled (w : Stream) (m k : Nat) :
    active (program w m k) (state (program w m) 0 (station empty) k) ↔
    29*m≤k ∧ station (history empty w m)=1 ∧ (k-29*m)%23=16 := by
  by_cases e : k<29*m
  · rw [sameState _ _ _ (by omega),program,if_pos e,Treadle.activeAt]
    apply iff_of_false _ (by rintro ⟨_,_⟩;omega)
    rintro ⟨n,h,_,a⟩
    unfold Treadle.event at a
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [complete,thenLoop,activeAt,Nat.add_sub_cancel_left]
  simp

theorem shortTest (q : Four) : station q=1 ↔ q.b=false ∧ q.c=false ∧ q.d=false := by
  cases q
  decide +revert +kernel

variable {x : Row} {w : Stream} {m : Nat}

theorem Loaded.alarm (g : Loaded x w m) (t : Nat) :
    (found x t ↔ alert w m t) ∧ (detector.fires (run x t) ↔ alert w m t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨l,h,r⟩ := (enabled _ _ _).mp a
    exact ⟨h,(k-29*m)/23,by unfold anchor period stride;omega⟩
  rintro ⟨u,n,rfl⟩
  exact ⟨29*m+(23*n+16),by unfold stride anchor period;omega,
    (enabled _ _ _).mpr ⟨by omega,u,by omega⟩⟩

theorem Loaded.lastThree (g : Loaded x w (m+4)) (t : Nat) :
    detector.fires (run x t) ↔
      (w (m+1)=false ∧ w (m+2)=false ∧ w (m+3)=false) ∧
      ∃k,t=356323*(m+4)+(stride*k+197544) := by
  rw [(g.alarm t).2,alert,shortTest,Treadle.window]

theorem Loaded.sameLoop (g : Loaded x w m) (t : Nat) :
    run x (356323*m+(stride+t)) sensor=run x (356323*m+t) sensor := by
  rw [run_add,run_add x]
  exact g.release.periodic t

end Rule30.ForwardLoom.Skein
