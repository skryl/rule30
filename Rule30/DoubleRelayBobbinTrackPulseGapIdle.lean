import Rule30.DoubleRelayBobbinTrackPulseGap

/-! Long uninterrupted high stretches freeze the next pair as well.
Consequently the simple growing-gap specialization eventually reads
only zero on every ordinary input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap
open Plan
set_option Elab.async false

def rest : Plan := ⟨fun _ => false,false,by intro _ _ h; contradiction⟩

theorem unoccupied (t : Nat) : ¬rest.port t := by
  rintro (h|⟨s,h,_⟩) <;> contradiction

def shift (x : Row) (t : Nat) : Row := fun i => run x t (i+2)

theorem independent (x : Row) : rest.Follows (shift x) := by
  have a (t : Nat) (i : Int) : shift x (t+1) i=step (shift x t) i := by
    unfold shift
    rw [run,step,step,show i+2-1=i-1+2 by omega,show i+2+1=i+1+2 by omega]
  exact ⟨fun t i _ => a t i,fun t _ i _ => a t i⟩

theorem lock {x : Row} {j : Nat} (h : ∀s,j≤s → s<j+18 → run x s 0=true) :
    run x (j+18) 3=false ∧ run x (j+18) 4=true := by
  have c (s : Nat) (l : j+9≤s) (e : s<j+9+9) : shift x s 0=true := by
    have v := (ordinary rest x).reset (j:=s-9)
      (fun k u w => h k (by omega) (by omega)) (fun k _ _ => unoccupied k)
    rw [Nat.sub_add_cancel (by omega)] at v
    exact v.2
  exact (independent x).reset (j:=j+9) c (fun k _ _ => unoccupied k)

theorem frozen {x : Row} {pairs : Bool} (g : (route pairs).Installed x)
    (i : Nat) (l : 2≤i) : run x (stamp i+3) 2=false := by
  have c (s : Nat) (u : stamp i-18≤s) (v : s<stamp i-18+18) : run x s 0=true := by
    rw [((ordinary _ x).actual g s).center]
    cases e : (route pairs).clock s with
    | true => rfl
    | false =>
      have none (m : Nat) (a : (route pairs).ask m=true)
          (a₁ : m≤s) (a₂ : s≤m+8) : False := by
        obtain ⟨k,rfl⟩ := (asks_iff m).mp a
        have large : 18≤stamp i := by have := spacing (i:=0) (j:=i) (by omega); omega
        have small : k<i := by
          by_cases h : i<k
          · have := spacing h
            omega
          have : i≠k := by intro z; subst k; omega
          omega
        cases i with
        | zero => omega
        | succ i =>
          have b : stamp k≤stamp i := by
            by_cases d : k=i
            · simp [d]
            have := spacing (i:=k) (j:=i) (by omega)
            omega
          rw [stamp] at u
          omega
      rcases fire.mp e with a|⟨k,_,a,rfl⟩
      · exact False.elim (none s a (by omega) (by omega))
      exact False.elim (none k a (by omega) (by omega))
  have z := (lock c).1
  have w := spacing (i:=0) (j:=i) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at z
  rw [(alarm g i).2.2.1,data,z]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.PulseGap
