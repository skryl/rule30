import Rule30.WatchHeadCanalTowChime

/-! Compare site zero directly to the unperturbed plate. The
first deviation, if any, flips an expected zero to a one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
namespace Chime
open Quick.Seven.Library
set_option maxRecDepth 8000

def beat (t : Nat) := Steer.wall (25*↑t) 0

theorem periodic (t : Nat) : beat (t+137)=beat t := by
  unfold beat Steer.wall Steer.base
  congr 2
  omega

variable {x : Row} {j : Int} {k t : Nat}

private theorem east (h : Steer.Present x j true) (l : 11≤j) (u : Nat) :
    run x u 0=Steer.wall (j+25*↑u) 0 := by
  have p := h.repeat (u/11)
  change Steer.Present (run x (11*(u/11))) (j+1*↑(u/11:Nat)) true at p
  conv => lhs; rw [show u=11*(u/11)+u%11 by omega,run_add,p.shield _ _ (by omega)]
  unfold Steer.wall Steer.base
  congr 2
  omega

private theorem west (h : Steer.Present x (19*↑(k+1:Nat)) false)
    (u : Nat) (l : u<65*k+39) :
    run x u 0=Steer.wall (19*↑(k+1:Nat)+25*↑u) 0 := by
  have p := h.repeat (u/65)
  change Steer.Present (run x (65*(u/65)))
    (19*↑(k+1:Nat)+(-19)*↑(u/65:Nat)) false at p
  rw [show 19*↑(k+1:Nat)+(-19)*↑(u/65:Nat)=(19:Int)*↑(k-u/65+1:Nat) by omega] at p
  have e := near p (t:=u%65) (by omega) (by omega)
  rw [←run_add,show 65*(u/65)+u%65=u by omega] at e
  rw [e]
  unfold Steer.wall Steer.base
  congr 2
  omega

private theorem high (h : Steer.Present x (19*↑(k+1:Nat)) false) :
    run x (65*k+39) 0=true ∧ Steer.wall (19*↑(k+1:Nat)+25*↑(65*k+39:Nat)) 0=false := by
  have p := h.repeat k
  change Steer.Present (run x (65*k)) (19*↑(k+1:Nat)+(-19)*↑k) false at p
  rw [show 19*↑(k+1:Nat)+(-19)*↑k=(19:Int) by omega] at p
  obtain ⟨a,b⟩ := change p
  rw [run_add]
  refine ⟨a,Eq.trans ?_ b⟩
  unfold Steer.wall Steer.base
  congr 2
  omega

variable {n : Nat} {a b : Bool}

def delay (t n : Nat) := 155+(65*(hops t n-1)+39)

private theorem aligned (t n r : Nat) :
    Steer.wall (port t n+54+25*↑r) 0=beat (t+r) := by
  have p := (length t n).2.2
  unfold beat Steer.wall Steer.base
  congr 2
  omega

private theorem launchBeat (t n : Nat) (a b : Bool) (r : Nat) :
    Steer.wall (port t n+shift a b+25*↑r) 0=beat (t+(lag a b+r)) := by
  have p := (length t n).2.2
  unfold beat Steer.wall Steer.base
  cases a <;> cases b <;> simp only [lag,shift,Bool.false_eq_true,↓reduceIte] <;>
    congr 2 <;> omega

theorem before (h : Ready x (port t n) a b) (r : Nat)
    (l : (a || b)=true ∨ r<delay t n) :
    run x r 0=beat (t+r) := by
  have d := (length t n).1
  have u : 155<port t n-33 := by unfold port;omega
  by_cases e : r<lag a b
  · have v : lag a b≤155 := by unfold lag;split;decide;split <;> decide
    rw [←aligned t n,←Steer.run_wall]
    exact light_cone (fun i _ _ => h.lower i (by omega))
  let y := r-lag a b
  have q : r=lag a b+y := by unfold y;omega
  rw [q,run_add,←launchBeat t n a b]
  have p := h.launch
  cases f : (a || b)
  · rw [f] at p
    have g : a=false ∧ b=false := by cases a <;> cases b <;> simp_all
    obtain ⟨rfl,rfl⟩ := g
    have v := l.resolve_left (by decide)
    change r=155+y at q
    unfold delay at v
    rw [show port t n+shift false false=19*↑(hops t n-1+1:Nat) by
      change port t n+ -44=_;unfold port;omega] at p ⊢
    exact west p _ (by omega)
  rw [f] at p
  have g : -44≤shift a b := by unfold shift;split;decide;split <;> decide
  exact east p (by omega) _

theorem fire (h : Ready x (port t n) false false) :
    run x (delay t n) 0=true ∧ beat (t+delay t n)=false := by
  have d := (length t n).1
  have p := h.launch
  have q : port t n+shift false false=19*↑(hops t n-1+1:Nat) := by
    change port t n+ -44=_;unfold port;omega
  rw [q] at p
  change run x (lag false false+(65*(hops t n-1)+39)) 0=true ∧
    beat (t+(lag false false+(65*(hops t n-1)+39)))=false
  rw [run_add,←launchBeat t n false false,q]
  exact high p

end Chime
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
