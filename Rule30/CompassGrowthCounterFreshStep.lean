import Rule30.CompassGrowthCounterFreshGate

/-!
Recalibrate at every outgoing zero. The completed selector is
read before calibration of the next leg. Calibration, copying and
expansion are ordinary forward time on a single moving row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
open Ruler (frame add)
open Stop (odd)

def Record.shift (u : Record) (t : Nat) : Record :=
  ⟨frame u.data t,u.edge-2*↑t,u.key⟩

def Record.post (u : Record) := u.shift u.key.lag
def Record.choice (u : Record) := !u.data u.key.aux
def Record.target (u : Record) := route u.key.mass u.choice
def Record.remaining (u : Record) := 2*u.target+u.choice.toNat
def Record.resume (u : Record) := enter u.data u.edge u.target u.remaining
def Record.travel (u : Record) :=
  (calibrate u.data u.edge u.target).clock true u.remaining

def Record.delay (u : Record) : Nat :=
  match u.watch with
  | .more => 1
  | .start => u.key.period-length u.key.mass
  | .copy _ => u.key.lag+u.post.travel

def follow (u : Record) : Record :=
  match u.watch with
  | .more => u.shift 1
  | .start => u.shift (u.key.period-length u.key.mass)
  | .copy _ => u.post.resume

theorem physical (u : Record) : (follow u).data=frame u.data u.delay := by
  rw [follow,Record.delay]
  cases u.watch with
  | more | start => rfl
  | copy _ => simp only [add];rfl

variable {z : Row} {s : Int} {p : Place} {m : Nat} {u : Record}

def Legal (u : Record) (p : Place) :=
  Valid p ∧ ∃ z s, ∃ h : Ready z s, u=h.now p

theorem Ready.registered (h : Ready z s) (g : Valid p) : Legal (h.now p) p :=
  ⟨g,z,s,h,rfl⟩

theorem Ready.spawn (h : Ready z s) (a : 0<m) (b : Bool) :
    Legal (enter z s m (2*m+b.toNat)) (returnTo m b) := by
  rw [h.entered]
  exact h.registered (room a b)

theorem Ready.rolling (h : Ready z s) (g : Valid p) (j : 0<Scale.remaining p) :
    let y := h.now p
    0<y.delay ∧ follow y=h.now (next p) := by
  let q := h.track p.mass
  have a : length p.mass<q.period 0 := by
    have e : q.finish 0=q.start 0+2*budget p.mass := q.size 0
    have f := (q.bounds 0).2.2
    unfold budget length at *
    omega
  have advance {t : Nat} (e : (next p).mass=p.mass)
      (k : h.time p+t=h.time (next p)) : (h.now p).shift t=h.now (next p) := by
    rw [Record.shift,Ready.now,Ready.now]
    simp only [e,←add,←k]
    congr 1
    omega
  dsimp only
  rw [Record.delay,follow,h.observed g]
  obtain ⟨_,_,c,_⟩ := h.window g
  change p.left≤(h.track p.mass).finish 0 at c
  rw [←h.finished] at c
  cases p with
  | out m k =>
    change 0<length m-k at j
    have e : k≠length m := by omega
    rw [expect,if_neg e]
    refine ⟨Nat.succ_pos _,advance (by rw [next,if_neg e];rfl) ?_⟩
    simp only [next,if_neg e,Ready.time,Key.clock,Place.side,Place.left,Place.mass] at c ⊢
    omega
  | back m v =>
    have pos : 0<m := g.1
    change length m<(h.key m).period at a
    by_cases e : v=0
    · rw [expect,if_pos e]
      refine ⟨Nat.sub_pos_of_lt a,advance (by rw [next,if_pos e];rfl) ?_⟩
      have f : length m≤(h.key m).finish := by
        have b := (h.window (show Valid (entry m) from ⟨pos,Nat.zero_le _⟩)).2.2.1
        change length m-0≤(h.track m).finish 0 at b
        rw [h.finished];omega
      rw [next,if_pos e,e]
      simp only [show (h.key m).mass=m from rfl,entry,Ready.time,Key.clock,Place.side,Place.left,
        Place.mass,Ready.now,Bool.toNat_true,Bool.toNat_false,Nat.sub_zero]
      have u : 6*m*(h.key m).period=(6*m-1)*(h.key m).period+(h.key m).period := by
        rw [←Nat.succ_mul,show (6*m-1).succ=6*m by omega]
      omega
    rw [expect,if_neg e]
    refine ⟨Nat.succ_pos _,advance (by rw [next,if_neg e];rfl) ?_⟩
    simp only [next,if_neg e,Ready.time,Key.clock,Place.side,Place.left,Place.mass] at c ⊢
    omega

theorem Ready.posted (h : Ready z s) (g : 0<m) :
    let u := h.now (test m)
    Ready u.post.data u.post.edge ∧ u.post.choice=odd m ∧
      u.key.lag>0 ∧ u.post.edge<u.post.key.aux ∧ u.post.key.aux<0 := by
  let a := h.key m
  let q := h.track m
  let t := h.time (test m)
  have l : 2*pause s m<t := h.timed (p:=test m) ⟨g,Nat.le_refl _⟩
  have w : h.train.spacing (level m+1)=2*pause s m := q.d.double 0
  have p : h.train.distance (level m+1)<2*h.train.spacing (level m+1) :=
    (h.train.bounds _).2
  have e : 0<h.train.distance (level m+1) := Nat.lt_trans (Nat.succ_pos _) (h.train.bounds _).1
  have r : s≤0 := by
    by_cases b : s≤0
    · exact b
    have k := h.high s (by omega)
    rw [h.edge.1] at k
    cases k
  have f : a.aux=s-↑(h.train.distance (level m+1)) := rfl
  have k : 0<a.lag := by rw [show a=h.key m from rfl,h.arrival];exact Nat.succ_pos _
  refine ⟨(h.after t).after a.lag,?_,k,?_,?_⟩
  · change (!(h.now (test m)).received)=_
    rw [(h.received g).2,Bool.not_not]
  · change s-2*↑t-2*↑a.lag<a.aux
    omega
  change a.aux<0
  omega

theorem Legal.renew (h : Ready u.data u.edge) (a : 0<u.target) :
    Legal u.resume (returnTo u.target u.choice) ∧ 2*pause u.edge u.target<u.travel := by
  refine ⟨h.spawn a _,?_⟩
  rw [Record.travel,h.calibrated]
  exact h.timed (p:=returnTo u.target u.choice) (room a u.choice)

theorem Legal.advance (h : Legal u p) :
    0<u.delay ∧ Legal (follow u) (next p) := by
  obtain ⟨g,z,s,v,rfl⟩ := h
  by_cases a : 0<Scale.remaining p
  · obtain ⟨f,e⟩ := v.rolling g a
    rw [e];exact ⟨f,v.registered (fresh g)⟩
  cases p with
  | back m k => simp [Scale.remaining] at a
  | out m k =>
    have j : k=length m := by
      have x := g.2
      change ¬0<length m-k at a
      omega
    subst k
    have pos : 0<m := g.1
    let w := (v.now (test m)).post
    obtain ⟨r,b,l,_⟩ := v.posted pos
    have d : w.target=grow m := by
      change route m w.choice=_
      rw [show w.choice=odd m from b]
      rfl
    have y : 0<w.target := by rw [d];exact Nat.lt_trans pos (larger pos)
    have e : Legal w.resume (returnTo w.target w.choice) := (Legal.renew r y).1
    rw [d,show w.choice=odd m from b] at e
    rw [Record.delay,follow,v.observed g,expect,if_pos rfl,next,if_pos rfl]
    exact ⟨Nat.lt_of_lt_of_le l (Nat.le_add_right _ _),e⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
