import Rule30.CompassSwingRide

/-!
Each command reads one symbol by strict blank records.
The program header selects a bounded count and speed.
The signal is a single low cell at the second turn. It can
be recognized without completing the rest of the journey.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film Cursor Aligned Read Prepare Find opening)
open ForwardSlice (Device device)
open Queue (production body)
open CTS (Config next)
open Plan (Target)
open Siren (target flag Output)
open Pulse (Word)

structure State where
  point : Cursor
  slot : Nat

def Step (L : Film) (d : Device) (x : State) (lit : Bool) (y : State) :=
  ∃ u a, Read L x.point (some u) a ∧
    Ride L a (d.amount (3*x.slot) u) lit y.point ∧ y.slot=(x.slot+1)%d.size

def Signal (L : Film) (d : Device) (x : State) (t : Nat) (r : Int) :=
  ∃ u a c, Read L x.point (some u) a ∧
    let B := d.amount (3*x.slot) u
    B≠0 ∧ Prepare L a c ∧ Count L c.ray (B/16) c.time t ∧ r=c.ray ∧ L t r=false

def Tracks (p : Target) (L : Film) (x : State) (c : Config (target p).prog) :=
  x.slot=c.phase.val ∧ ∃ n, c.phase=Queue.phase (target p).prog (3*n) ∧
    Aligned (target p).prog L x.point (opening n c.tape)

variable {L : Film} {x y z : State} {d : Device} {f g : Bool} {t : Nat} {r : Int}
variable {p : Target} {c : Config (target p).prog}

theorem Step.unique (h : Step L d x f y) (k : Step L d x g z) : f=g ∧ y=z := by
  obtain ⟨u,a,h,j,l⟩ := h
  obtain ⟨v,b,k,m,n⟩ := k
  obtain ⟨e,rfl⟩ := h.unique k
  obtain rfl := Option.some.inj e
  obtain ⟨rfl,q⟩ := j.unique m
  cases y;cases z
  exact ⟨rfl,(State.mk.injEq ..).mpr ⟨q,l.trans n.symm⟩⟩

theorem Step.forward (h : Step L d x f y) (e : x.point.ray< -2) :
    x.point.time<y.point.time := by
  obtain ⟨_,_,a,b,_⟩ := h
  exact Nat.lt_of_lt_of_le (a.forward e).1 b.forward

theorem Step.hear (h : Step L d x true y) (e : x.point.ray< -2) :
    ∃ t r, Signal L d x t r ∧ x.point.time<t ∧ t<y.point.time := by
  obtain ⟨b,a,i,q,_⟩ := h
  rw [Ride] at q
  split at q
  · have := q.2;contradiction
  rename_i u
  obtain ⟨c,t,v,f,k,l,m,s,_⟩ := q
  have g := i.forward e
  have := later f (by omega)
  have := k.forward
  have := m.1
  rw [journey] at s
  exact ⟨t,c.ray,⟨b,a,c,i,u,f,k,rfl,by simpa using l.symm⟩,by omega,by omega⟩

theorem Step.low (h : Step L d x f y) (k : Signal L d x t r) : f=true := by
  obtain ⟨b,a,i,q,_⟩ := h
  obtain ⟨b',a',c,i',u,w,n,rfl,g⟩ := k
  obtain ⟨e,rfl⟩ := i.unique i'
  obtain rfl := Option.some.inj e
  rw [Ride,if_neg u] at q
  obtain ⟨j,l,v,m,s,rfl,_⟩ := q
  obtain rfl := w.unique m
  obtain rfl := n.unique s
  rw [g];rfl

theorem outputs (p : Target) (j : Nat) (b : Bool) :
    let v := production (target p).prog j b
    (body v=0 ∨ 32≤body v) ∧ (decide (body v/16%2=1)=true ↔ v=flag) := by
  let v := production (target p).prog j b
  have e : v=flag ∨ ∃ w, v=Siren.encode w := Siren.outputs p (Queue.phase _ j) b
  change (body v=0 ∨ 32≤body v) ∧ (decide (body v/16%2=1)=true ↔ v=flag)
  rcases e with h|⟨w,h⟩
  · rw [h];decide +kernel
  rw [h,Siren.ordinaryBit]
  constructor
  · cases w with
    | nil => exact Or.inl rfl
    | cons u w => rw [Siren.first,body,body];omega
  constructor
  · intro h;contradiction
  intro e
  have := Siren.ordinaryBit w
  rw [e,Siren.markerBit] at this
  contradiction

theorem Tracks.edge (h : Tracks p L x c) : x.point.ray< -2 := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.high.1

theorem Tracks.nonempty (h : Tracks p L x c) {u : Bool} {a : Cursor}
    (k : Read L x.point (some u) a) : c.tape≠[] := by
  obtain ⟨_,_,_,v⟩ := h
  intro e
  rw [e] at v
  obtain ⟨_,z,_⟩ := ForwardTandem.vacant v
  have := (k.unique z).1
  contradiction

theorem Tracks.command (h : Tracks p L x c) (g : c.tape≠[]) :
    ∃ f y, Step L (device (target p).prog) x f y ∧
      Tracks p L y (next c) ∧ (f=true ↔ Output p c=flag) := by
  let q := (target p).prog
  obtain ⟨i,n,e,a⟩ := h
  cases c with
  | mk j w =>
    dsimp only at i e a g
    subst j
    cases w with
    | nil => contradiction
    | cons b w =>
      let v := production q (3*n) b
      obtain ⟨u,t,k⟩ := ForwardTandem.pop a
      obtain ⟨d,bit⟩ := outputs p (3*n) b
      obtain ⟨r,m,y,_⟩ := ride k v d
      have turn : next (Config.mk (Queue.phase q (3*n)) (b::w))=
          Config.mk (Queue.phase q (3*(n+1))) (w++v) := by
        rw [Nat.mul_succ]
        cases b <;> simp [v,next,production] <;> exact Fin.ext (Queue.rotation ..)
      refine ⟨_,⟨r,(x.slot+1)%q.size⟩,⟨b,u,t,?_,rfl⟩,?_,bit⟩
      · rw [i,(ForwardDelay.entries ..).1]
        exact m
      rw [turn]
      refine ⟨?_,n+1,rfl,y⟩
      dsimp only
      rw [i,Nat.mul_succ]
      exact Queue.rotation q (3*n)

theorem Tracks.advance (h : Tracks p L x c) (k : Step L (device (target p).prog) x f y) :
    Tracks p L y (next c) ∧ (f=true ↔ Output p c=flag) := by
  obtain ⟨_,_,g,_,_⟩ := id k
  obtain ⟨_,_,s,t,r⟩ := h.command (h.nonempty g)
  obtain ⟨rfl,rfl⟩ := k.unique s
  exact ⟨t,r⟩

theorem Tracks.signal (h : Tracks p L x c) :
    (∃ t r, Signal L (device (target p).prog) x t r) ↔ Output p c=flag := by
  constructor
  · rintro ⟨t,r,z⟩
    obtain ⟨_,_,_,g,_⟩ := id z
    obtain ⟨_,_,s,_,e⟩ := h.command (h.nonempty g)
    exact e.mp (s.low z)
  intro e
  have l : c.tape≠[] := by
    intro f
    rw [Output,f] at e
    contradiction
  obtain ⟨_,_,s,_,v⟩ := h.command l
  rw [v.mpr e] at s
  obtain ⟨t,r,g,_⟩ := s.hear h.edge
  exact ⟨t,r,g⟩

end Rule30.Rotor.Front.Pair.Compass.Swing
