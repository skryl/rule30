import Rule30.WatchHeadCanalAnthemRoute

/-! A one-cell diagnostic at the distant end. The entire history
includes the earlier assignments and every oscillator comparison
across both the moving and stationary interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Watched.Control.Seven.Edge Sound
open Prime.Wire (regular Broken)

variable (n : Nat) (u : Choices)

def forced (v : Bool) (t : Nat) :=
  if t<date n then path n u t else run (send n u v) (t-date n)

theorem identityPin : forced n u (receive n u 6)=path n u := by
  funext t
  rw [forced,send,identity]
  split
  · rfl
  rename_i l
  rw [←after,Nat.add_sub_cancel' (by omega : date n≤t)]

theorem continuing (v : Bool) (i : Nat) : forced n u v (date n+i)=run (send n u v) i := by
  rw [forced,if_neg (by omega),Nat.add_sub_cancel_left]

theorem startPhase (i : Nat) (l : i≤date n) : Lower (path n u i) 0 (i+n) := by
  by_cases q : u=allHigh
  · rw [q,genuine]
    exact before n i (by unfold date at l;unfold stamp;omega)
  simpa only [site,Int.sub_self] using Fork.westward (stays n u q i) n

private theorem remains (v : Bool) (i : Nat)
    (l : ∀j<i,¬hit (run (send n u v) j) 0) :
    Lower (run (send n u v) i) 0 (date n+n+i) := by
  induction i with
  | zero =>
    intro k
    rw [run,send,trial,if_neg (by omega),receive]
    exact startPhase n u _ (by omega) k
  | succ i ih => exact (ih (fun j h => l j (by omega))).next (l _ (by omega))

theorem silentPin (d : 0<n) : regular n (forced n u true) := by
  intro i
  rw [forced]
  split
  · rename_i l
    exact Sound.normal (startPhase n u _ (by omega))
  rename_i l
  have e := remains n u true (i-date n) (fun j _ => by simpa using high n u d 0 j)
  rw [show date n+n+(i-date n)=i+n by omega] at e
  exact Sound.normal e

theorem triggerPin (d : 0<n) : Broken n (forced n u false) (stamp n+1) := by
  refine ⟨by unfold stamp;omega,?_,(broken n).expected,?_⟩
  · intro i l
    rw [forced]
    split
    · exact Sound.normal (startPhase n u _ (by omega))
    rename_i h
    have g := remains n u false (i-date n) (fun j e =>
      (low n u d).2 j (by unfold stamp at l;unfold date at e;omega))
    rw [show date n+n+(i-date n)=i+n by omega] at g
    exact Sound.normal g
  rw [show stamp n+1=date n+(20+1) by unfold stamp date;omega,continuing,run]
  exact disturbed (remains n u false 20 (low n u d).2)
    ((atZero _).mpr (low n u d).1) (by unfold date;omega)

theorem pin (d : 0<n) :
    let y := receive n u
    (∀i<date n,(i+n)%13=4 → Prime.packet 0 (path n u i)=Prime.idle) ∧
    Prime.packet 0 y=(if u=allHigh then Prime.prime else Prime.idle) ∧
    Prime.accepts (Prime.packet 0 y)=true ∧ (y 6=false ↔ u=allHigh) ∧
    forced n u (y 6)=path n u ∧ regular n (forced n u true) ∧
    Broken n (forced n u false) (date n+21) := by
  obtain ⟨a,b,c⟩ := signal n u d
  refine ⟨fun i l => untouched n u d i (Or.inl l),a,b,c,identityPin n u,silentPin n u d,?_⟩
  rw [show date n+21=stamp n+1 by unfold date stamp;omega]
  exact triggerPin n u d

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
