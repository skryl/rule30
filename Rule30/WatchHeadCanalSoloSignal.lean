import Rule30.WatchHeadCanalSoloAdapter

/-! The exact first disturbance of the site-zero clock reveals
the selected cell. Three highs alone suffice to read the alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Gate
open Quick.Seven.Library
open Tow.Chime (beat trip noTrip)
set_option maxRecDepth 10000

def heard (x : Row) := ∃s,trip (fun r => run x r 0) s
def due (t n : Nat) := t+136+(65*(hops t n-1)+39)

theorem quiet (x : Row) (j : Int) (l : 11≤j) (h : Steer.Present x j true) (u : Nat) :
    run x u 0=Steer.wall (j+25*↑u) 0 := by
  have p := h.repeat (u/11)
  change Steer.Present (run x (11*(u/11))) (j+1*↑(u/11:Nat)) true at p
  conv => lhs; rw [show u=11*(u/11)+u%11 by omega,run_add,p.shield _ _ (by omega)]
  unfold Steer.wall Steer.base
  congr 2
  omega

private theorem approach {x : Row} {k : Nat}
    (h : Steer.Present x (19*↑(k+1:Nat)) false)
    (u : Nat) (l : u<65*k+39) :
    run x u 0=Steer.wall (19*↑(k+1:Nat)+25*↑u) 0 := by
  have p := h.repeat (u/65)
  change Steer.Present (run x (65*(u/65)))
    (19*↑(k+1:Nat)+(-19)*↑(u/65:Nat)) false at p
  rw [show 19*↑(k+1:Nat)+(-19)*↑(u/65:Nat)=(19:Int)*↑(k-u/65+1:Nat) by omega] at p
  have e := Tow.Chime.near p (t:=u%65) (by omega) (by omega)
  rw [←run_add,show 65*(u/65)+u%65=u by omega] at e
  rw [e]
  unfold Steer.wall Steer.base
  congr 2
  omega

private theorem aligned (t n r : Nat) :
    Steer.wall (port t n+116+25*↑r) 0=beat (t+r) := by
  have p := (length t n).2.2
  unfold beat Steer.wall Steer.base
  congr 2
  omega

private theorem launched (t n : Nat) (b : Bool) (r : Nat) :
    Steer.wall (port t n+shift b+25*↑r) 0=beat (t+(lag b+r)) := by
  have p := (length t n).2.2
  unfold beat Steer.wall Steer.base
  cases b <;> simp only [lag,shift,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> omega

theorem active {x : Row} {t n : Nat} {b : Bool} (h : Ready x (port t n) b)
    (r : Nat) (l : b=true ∨ t+r<due t n) :
    run x r 0=beat (t+r) := by
  have d := (length t n).1
  have u : 136<port t n-32 := by unfold port;omega
  by_cases e : r<lag b
  · have v : lag b≤136 := by cases b <;> decide
    rw [←aligned t n,←Steer.run_wall]
    exact light_cone (fun i _ _ => h.lower i (by omega))
  let y := r-lag b
  have q : r=lag b+y := by unfold y;omega
  rw [q,run_add,←launched t n b]
  have p := h.launch
  cases b with
  | true => exact quiet _ _ (by change 11≤port t n+ -33;omega) p _
  | false =>
    have v := l.resolve_left (by decide)
    change r=136+y at q
    unfold due at v
    rw [show port t n+shift false=19*↑(hops t n-1+1:Nat) by
      change port t n+ -46=_;unfold port;omega] at p ⊢
    exact approach p _ (by omega)

theorem pulse {x : Row} {t n : Nat} (h : Ready x (port t n) false) :
    run x (136+(65*(hops t n-1)+39)) 0=true := by
  have d := (length t n).1
  have p := h.launch.repeat (hops t n-1)
  change Steer.Present (run (run x 136) (65*(hops t n-1)))
    (port t n+ -46+ -19*↑(hops t n-1:Nat)) false at p
  rw [show port t n+ -46+ -19*↑(hops t n-1:Nat)=19 by unfold port;omega] at p
  rw [run_add,run_add]
  exact (Tow.Chime.change p).1

theorem closing (t n : Nat) :
    beat (due t n-11)=true ∧ beat (due t n-10)=true ∧ beat (due t n)=false := by
  have p := (length t n).2.2
  have d := (length t n).1
  unfold port at p
  have v : Steer.wall (19+25*28) 0=true ∧ Steer.wall (19+25*29) 0=true ∧
      Steer.wall (19+25*39) 0=false := by decide +kernel
  unfold beat due Steer.wall Steer.base at *
  generalize hops t n=k at *
  simp only [Int.zero_sub] at *
  refine ⟨Eq.trans ?_ v.1,Eq.trans ?_ v.2.1,Eq.trans ?_ v.2.2⟩ <;> congr 2 <;> omega

end Gate
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
