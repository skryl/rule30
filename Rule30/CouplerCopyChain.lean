import Rule30.CopperBarrier

/-! Complete Canal pulses on any one Rule 30 orbit lie on a single
trajectory. A missed head predating a fresh launch cannot have produced
a different such pulse anywhere on the orbit. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d e : Int} {t u : Nat}

theorem follows (h : Pulse x d) (g : Pulse (run x t) e) :
    ∃ m : Nat,t=129*m ∧ e=d-41*↑m := by
  have a := (Copper.phase (T:=0) (x:=x) h.1 g.1).mp ⟨0,fun _ _ => rfl⟩
  unfold Copper.phaseKey at a
  let k : Int := (e-d)/41
  have v : e=d+41*k := by unfold k;omega
  let n := t+(-k).toNat+1
  let m := (↑n+k-1).toNat
  have z : ↑m=↑n+k-1 := by unfold m n;omega
  have b := (h.arrival n).1.1
  rw [show 129*n=t+(129*n-t) by unfold n;omega,run_add,
    show d-41*↑n=e-41*↑(m+1:Nat) by omega] at b
  have l := Nat.le_of_not_gt
    (fun f => Frontier.guarded (j:=⟨10,by decide⟩) g.1 m _ f b)
  change 129+129*m≤129*n-t at l
  have eq : e=d-41*↑(-k).toNat := by omega
  have c := g.now
  rw [eq] at c
  have f := Nat.le_of_not_gt (fun q => (h.arrival (-k).toNat).1.2 t q c)
  exact ⟨(-k).toNat,by omega,eq⟩

theorem chain (h : Pulse (run x t) d) (g : Pulse (run x u) e) (a : t≤u) :
    ∃ m : Nat,u=t+129*m ∧ e=d-41*↑m := by
  rw [show u=t+(u-t) by omega,run_add] at g
  obtain ⟨m,r,p⟩ := follows h g
  exact ⟨m,by omega,p⟩

theorem fresh {k : Nat} (g : Pulse (run x (u+k)) d) (l : k≤129)
    (v : ∀ y,Pulse y (d+41) → run y (129-k)≠run x u) :
    Pulse (run x t) e ↔ ∃ m : Nat,t=u+k+129*m ∧ e=d-41*↑m := by
  constructor
  · intro h
    by_cases a : u+k≤t
    · exact chain g h a
    obtain ⟨m,r,p⟩ := chain h g (by omega)
    have f := (h.arrival (m-1)).2
    rw [show e-41*↑(m-1:Nat)=d+41 by omega] at f
    apply False.elim
    apply v _ f
    rw [←run_add,←run_add,show t+(129*(m-1)+(129-k))=u by omega]
  rintro ⟨m,rfl,rfl⟩
  rw [run_add]
  exact (g.arrival m).2

theorem quietHalf {p : Nat} (h : Lower (run x u) d p) (g : Off (run x u) d) :
    ¬Pulse (run x t) e := by
  intro f
  have a := (Copper.phase f.1 h).mp ⟨0,fun _ _ => rfl⟩
  unfold Copper.phaseKey at a
  let k := (d-e)/41
  have v : d=e+41*k := by unfold k;omega
  let n := u+(-k).toNat
  let m := (↑n+k).toNat
  have z : ↑m=↑n+k := by unfold m n;omega
  have s := (f.arrival n).1.1
  rw [←run_add,show t+129*n=u+(t+129*n-u) by unfold n;omega,run_add,
    show e-41*↑n=d-41*↑m by omega] at s
  exact g m _ s

end Rule30.Coupler.Copy
