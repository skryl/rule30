import Rule30.DoubleLiveRouteModPass

/-!
Finite installation, every-tick halting, and physical controller
dispatch between arbitrarily many two-register transfers. The
per-code control window is independent of both operand and capacity.
-/
namespace Rule30.Two.Scale.Modular
open Double.Live

def reserve (c : Code) (m : Nat) := max (m+1) (c.states+1)
def load (c : Code) (v : List Bool) := board c (reserve c v.length) (v.count true) 0
def encoder (c : Code) := encoding (load c)

variable {c : Code} {m n k d y : Nat} {z : Row}

theorem prepare (c : Code) (b : n≤m) :
    Ready c (reserve c m) n ((encoder c).row (Halve.input m n)) := by
  have a : load c (Halve.input m n)=board c (reserve c m) n 0 := by
    simp [load,Halve.input,List.count_replicate,show n+(m-n)=m by omega]
  rw [encoder,encoded,a]
  exact ⟨fits_seed _ _ _,by unfold reserve;omega,by unfold reserve;omega⟩

theorem initial (b : Ready c m n z) : Rel c (start c n) z := by
  have g : At c m n 0 n n 0 z := ⟨b,Nat.zero_le _,by simp,by simp [mass,growth]⟩
  have h : Rel c (start c n) (run z (time c m 0 n 0)) := .test g
  simpa only [time,scan,Halve.tick,Halve.point,Nat.mul_zero,Nat.add_zero,run] using h

theorem valid (c : Code) (b : n≤m) :
    (simulation c).Rel (start c n) ((encoder c).row (Halve.input m n)) :=
  initial (prepare c b)

theorem classification (c : Code) (n : Nat) :
    Halts (step (program c)) (stopped (program c)) (start c n) ↔
      ∃ k, Val n k ∧ gate c k (address c (n/2^k))=true := by
  rw [(simulation c).correct (valid c (Nat.le_refl n))]
  have g := (prepare c (Nat.le_refl n)).event
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,v,u,_⟩ := (g _).mp h
    exact ⟨j,v,u⟩
  rintro ⟨j,v,u⟩
  exact ⟨_,(g _).mpr ⟨j,v,u,rfl⟩⟩

theorem Ready.enter (b : Ready c m n z) (e : n=2^k*d) (l : 0<d) :
    At c m n k d (mass c k d) 0 z := by
  have g := Nat.le_trans (Nat.le_mul_of_pos_right (2^k) l)
    (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.le_of_lt b.fit))
  have h := Nat.pow_pos (n:=k) (by decide : 0<2)
  exact ⟨b,(Nat.le_log2 (show m≠0 by omega)).mpr g,e,Nat.zero_add _⟩

/-- On every positive even transfer, the fixed-window decoder
and a single rate bit recover the next test on the actual source
orbit. All taps arrive before that test in the same unedited row. -/
theorem Ready.reload (b : Ready c m n z) (e : n=2^(k+1)*d) (l : 0<d) :
    let t := endTick (power c) m n k
    let u := Halve.tick (cap (power c) m) (k+1) 0
    let w := run z t
    let j := mass c k (2*d)/2
    let prev := check c k (2*d) 0 j false
    let next := test (power c) (k+1) (Modular.signal w) (Modular.decoder c w,phase c 0)
      (amount c k (2*d)*j) 0 false
    Modular.decoder c w=c.reload (key c k (2*d)) (phase c j) ∧
    Modular.signal w=c.fast (Modular.decoder c w) ∧
    t+(128*(c.states+1)+58)<u ∧
    Rel c prev w ∧ step (program c) prev=next ∧
    iterateSource (step (program c)) (start c n) (cost c (k+1) d)=next ∧
    Rel c next (run z u) ∧ ∀ i<u, ¬Halve.alarm.fires (run z i) := by
  have g := e
  rw [Nat.pow_succ,Nat.mul_assoc] at g
  have h := b.enter e l
  let j := mass c k (2*d)/2
  have r : At c m n k (2*d) 0 (2*j) z :=
    ⟨b,by have := h.height;omega,g,by rw [Nat.add_zero];exact (mass_even c k d).symm⟩
  obtain ⟨p,q⟩ := r.even
  rw [r.closed] at p q
  have v : Rel c (check c k (2*d) 0 j false) (run z (endTick (power c) m n k)) := by
    rw [← r.closed];exact .test r
  have u : Rel c (entry c (k+1) d) (run z (Halve.tick (cap (power c) m) (k+1) 0)) := by
    have f : Rel c (entry c (k+1) d) (run z (time c m (k+1) d 0)) := .test h
    simpa only [time,scan,Nat.mul_zero] using f
  have w : step (program c) (check c k (2*d) 0 j false)=entry c (k+1) d := by
    have f := transfer c k d l
    have y := pairs c k (2*d) 0 0 j
    rw [Nat.zero_add,Nat.zero_add,show 2*j=mass c k (2*d) from (mass_even c k d).symm] at y
    rw [entry,then_more,y,iterateSource,iterateSource] at f
    exact f
  dsimp only
  refine ⟨p,q,b.window _,v,?_,?_,?_,?_⟩
  · rw [w,q,p,entry,check,quick,control,advance,mass_next];rfl
  · rw [reached _ _ _ l e,q,p,entry,check,quick,control,advance,mass_next];rfl
  · rw [q,p]
    unfold entry check quick control at u
    rw [advance,mass_next] at u
    exact u
  intro i f
  apply h.early
  unfold endTick Halve.tick Halve.point at *
  omega

theorem Ready.terminal (b : Ready c m n z) (v : Val n k) :
    ∃ d y, n=2^k*d ∧ mass c k d=2*y+1 ∧
      iterateSource (step (program c)) (start c n) (oddCost c k d y)=
        check c k d 0 y true ∧
      Rel c (check c k d 0 y true) (run z (endTick (power c) m n k)) ∧
      Rel c (step (program c) (check c k d 0 y true)) (run z (endTick (power c) m n k+59)) ∧
      Modular.signal (run z (endTick (power c) m n k))=c.accept (key c k d) (phase c y) ∧
      ∀ t, Halve.alarm.fires (run z t) ↔
        c.accept (key c k d) (phase c y)=true ∧ t=endTick (power c) m n k+59 := by
  obtain ⟨d,e,h⟩ := v.split
  have := parity c k d
  obtain ⟨y,f⟩ : ∃ y, mass c k d=2*y+1 := ⟨mass c k d/2,by omega⟩
  have r : At c m n k d 0 (2*y+1) z :=
    ⟨b,v.limit (Nat.le_of_lt b.fit),e,by omega⟩
  refine ⟨d,y,e,f,arrived e f,?_⟩
  rw [← r.closed]
  exact ⟨.test r,r.exit,r.odd⟩

theorem Ready.steer (b : Ready c m n z) (v : Val n k) (u : Bool) (t : Nat) :
    Halve.alarm.fires (run (Route.write (run z (endTick (power c) m n k+58)) u) t) ↔
      t=1 ∧ u=true :=
  Stripes.Ready.steer b.row (Nat.le_of_lt b.fit) v u t

end Rule30.Two.Scale.Modular
