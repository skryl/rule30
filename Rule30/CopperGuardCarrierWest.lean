import Rule30.CopperGuardCarrierGap

/-!
On an armed gap, a high at distance d gives the unique report
at d−2. A low never gives a report. The sensor is enabled from
tick zero through the infinite future.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Plan.Pinned (Held)

abbrev State := Bool × Bool × Bool

def last (s : State) := s.2.2

def advance (s : State) (v : Bool) : State :=
  (localRule true s.1 s.2.1,localRule s.1 s.2.1 s.2.2,localRule s.2.1 s.2.2 v)

def readState (x : Row) (t : Nat) : State :=
  (run x t (-2),run x t (-1),run x t 0)

def bad : State := (true,true,false)

theorem excludes : ∀ a b c d : Bool, advance (a,b,c) d≠bad := by decide +kernel

theorem quiet : ∀ a b c d e f g : Bool,
    let s : State := (a,b,c)
    let u := advance s d
    let v := advance u e
    let w := advance v f
    let z := advance w g
    s≠bad → (!last s && !last u && last v && last w && last z)≠true := by
  decide +kernel

theorem nextRead {x : Row} (h : Held x (-3)) (t : Nat) :
    readState x (t+1)=advance (readState x t) (run x t 1) := by
  unfold readState advance
  rw [run,step,step,step,show (-2:Int)-1= -3 by decide,h]
  rfl

theorem quietAfter {x : Row} (h : Gap x 0) (t : Nat) : listen x t≠true := by
  obtain ⟨p,b,c⟩ := home h
  have k : readState x t≠bad := by
    cases t with
    | zero => simp [readState,run,b,c,bad]
    | succ t => rw [nextRead p];exact excludes _ _ _ _
  have e (i : Nat) : run x i 0=last (readState x i) := rfl
  unfold listen report
  simp only [Nat.add_zero,e]
  rw [nextRead p (t+3),nextRead p (t+2),nextRead p (t+1),nextRead p t]
  exact quiet _ _ _ _ _ _ _ k

theorem initial {x : Row} (h : Gap x 0) :
    ((x 0 && run x 1 0 && run x 2 0)=x 0) ∧
    (x 0=false → run x 1 0=true → run x 2 0=false) := by
  obtain ⟨p,b,c⟩ := home h
  change (last (readState x 0) && last (readState x 1) && last (readState x 2))=_ ∧
    (_ → last (readState x 1)=true → last (readState x 2)=false)
  have z : readState x 0=(true,false,x 0) := by simp [readState,run,b,c]
  rw [nextRead p 1,nextRead p 0,z]
  exact (show ∀ a b c : Bool,
      let s : State := (true,false,a)
      let u := advance s b
      let v := advance u c
      (last s && last u && last v)=a ∧ (a=false → last u=true → last v=false) by decide) _ _ _

theorem answer {x : Row} {d : Nat} (h : Gap x d) (t : Nat) :
    listen x t=true ↔ t+2=d ∧ x d=true := by
  have z (i : Nat) (g : i<d) : run x i 0=false :=
    (approach h i (by omega)).1.2.2.2 _ (by omega) (by omega)
  obtain ⟨a,b⟩ := approach h d (Nat.le_refl d)
  rw [Nat.sub_self] at a b
  rw [Int.natCast_zero] at b
  by_cases f : d≤t
  · have e : listen x t=listen (run x d) (t-d) := by
      simp only [listen,←run_add,←Nat.add_assoc,Nat.add_sub_of_le f]
    rw [e,iff_false_intro (quietAfter a _)]
    simp [show t+2≠d by omega]
  have k := initial a
  by_cases r : t+2=d
  · have e : listen x t=run x d 0 := by
      unfold listen report
      simp only [Nat.add_zero,z t (by omega),z (t+1) (by omega),Bool.not_false,
        Bool.true_and,r,show t+3=d+1 by omega,show t+4=d+2 by omega,
        run_add x d 1,run_add x d 2]
      exact k.1
    rw [e,b];simp [r]
  rw [iff_false_intro (show ¬(t+2=d ∧ x ↑d=true) by omega),iff_false]
  intro g
  simp only [listen,report,Bool.and_eq_true,Bool.not_eq_true'] at g
  by_cases w : t+2<d
  · have e := g.1.1.2;rw [z _ w] at e;contradiction
  have u := g.1.1.1.2
  rw [show t+1=d by omega] at u
  have v := g.1.1.2
  rw [show t+2=d+1 by omega,run_add] at v
  have q := g.1.2
  rw [show t+3=d+2 by omega,run_add,k.2 u v] at q
  contradiction

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
