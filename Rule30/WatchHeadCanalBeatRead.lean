import Rule30.WatchHeadCanalBeatShut

/-! Read literal eastern bits on successive ticks. After the last
opportunity the stationary pair remains silent for every suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Compare (Clear)
open Gap (Blank)

def setup (n : Nat) := List.replicate n false ++ finish
def Origin (x : Row) (n : Nat) := West x (prepare (setup n))

theorem capacity (n : Nat) : (setup n).length=n+31 := by
  simp [setup,finish,ending]

theorem front (n : Nat) : setup (n+1)=false::setup n := by
  rw [setup,List.replicate_succ,List.cons_append,setup]

variable {x : Row} {n d k : Nat}

theorem Origin.low (p : Origin x (n+1)) : x 0=false := by
  rw [Origin,front,prepare] at p
  exact p.head

theorem Origin.restart (p : Origin x (n+1)) (z : x 1=false) :
    Origin (Rule30.step x) n := by
  rw [Origin,front,prepare] at p
  exact p.shift (by simp [hit,z])

theorem Origin.closed (p : Origin x 0) : ¬Watched.alarm.eventually x :=
  silent p

theorem travels (p : Origin x n) (z : Blank x k) (l : d≤n) (r : d≤k) :
    Clear x d ∧ Origin (run x d) (n-d) ∧ Blank (run x d) (k-d) ∧
    run x d (1+↑(k-d))=x (1+↑k) :=
  Gap.travelsFor Origin.low Origin.restart p z l r

theorem pulse (p : Origin x n) (z : Blank x k) (l : k<n) (f : x (1+↑k)=true) :
    Watched.Control.First x k := by
  obtain ⟨a,b,_,e⟩ := travels (d:=k) p z (by omega) (by omega)
  rw [show n-k=n-(k+1)+1 by omega] at b
  rw [Nat.sub_self,Int.natCast_zero,Int.add_zero,f] at e
  exact ⟨(atZero _).mpr ⟨b.low,e⟩,a⟩

theorem never (p : Origin x n) (z : Blank x n) : ¬Watched.alarm.eventually x := by
  obtain ⟨a,b,_,_⟩ := travels (d:=n) p z (by omega) (by omega)
  rw [Nat.sub_self] at b
  rintro ⟨t,f⟩
  by_cases l : t<n
  · exact a t l f
  exact b.closed ⟨t-n,by rw [←run_add,show n+(t-n)=t by omega];exact f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
