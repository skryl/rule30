import Rule30.CanalBallotGateMatch

/-! The westmost defect is a directly readable Boolean result at
two successive locations. No inversion or table lookup is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate

def restart (x : Row) (d : Int) (u : Bool) := switch (run x 63) (d+50) u
def resume (x : Row) (d : Int) (u v : Bool) := switch (run (restart x d u) 23) (d+44) v

/-- With both switches false this is just an ordinary orbit. -/
def path (x : Row) (d : Int) (u v : Bool) (i : Nat) : Row :=
  if i<63 then run x i else if i<86 then run (restart x d u) (i-63)
  else run (resume x d u v) (i-86)

variable {x : Row} {d : Int} {a b u v : Bool} {t k j z w : Nat}
set_option Elab.async false

theorem genuine (x : Row) (d : Int) : path x d false false=run x := by
  funext i
  simp only [path,resume,restart,ordinary,←run_add]
  split
  · rfl
  split
  · rw [show 63+(i-63)=i by omega]
  rw [show 63+23+(i-86)=i by omega]

theorem after (x : Row) (d : Int) (u v : Bool) (i : Nat) :
    path x d u v (86+i)=run (resume x d u v) i := by
  rw [path,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem Input.front (h : Input x d a b) :
    trace x d 11 63 ∧ Match (run x 63) d 360 74 (Gate.front a b) :=
  h.start.play (first a b).1 (by decide)

theorem Input.middle (h : Input x d a b) (u : Bool) :
    trace (restart x d u) d 74 23 ∧
    Match (run (restart x d u) 23) d 337 97 (Gate.middle a b u) := by
  have e := h.front.2.edited 49 u
  rw [show d+1+↑(49:Nat)=d+50 by omega] at e
  exact e.play (second a b u).1 (by decide)

theorem Input.tail (h : Input x d a b) (u v : Bool) :
    Match (resume x d u v) d 337 97 (Gate.tail a b u v) := by
  have q := (h.middle u).2.edited 43 v
  rw [show d+1+↑(43:Nat)=d+44 by omega] at q
  exact q

theorem Match.natural (h : Match x d k t z) (e : z%2^j=w)
    (l : j≤k) (g : j≤532) (bits : ∀ i : Fin j, w.testBit i.val=ground t (532-i.val)) :
    ∀ i≤d+↑j,x i=Poll.sea d t i := by
  intro i m
  by_cases r : i≤d
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,i=d-↑u := ⟨(d-i).toNat,by omega⟩
    rw [h _ (by omega),lower,Poll.seaLower]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,i=d+1+↑u := ⟨(i-d-1).toNat,by omega⟩
  have q : u<j := by omega
  have p := bits ⟨u,q⟩
  dsimp only at p
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true q,Bool.true_and] at p
  rw [h.read (by omega),Poll.sea,show ((d-(d+1+↑u))%533).toNat=532-u by omega,p]

theorem Input.firstBit (h : Input x d a b) :
    (∀ i<d+50, run x 63 i=Poll.sea d 74 i) ∧ run x 63 (d+50)=(!a && b) := by
  obtain ⟨_,p,q⟩ := first a b
  have r := h.front.2.natural p (by decide) (by decide) (by decide +kernel)
  refine ⟨fun i l => r i (by omega),?_⟩
  rw [show d+50=d+1+↑(49:Nat) by omega,h.front.2.read (by decide),q]

theorem Input.secondBit (h : Input x d a b) (u : Bool) :
    (∀ i<d+44, run (restart x d u) 23 i=Poll.sea d 97 i) ∧
    run (restart x d u) 23 (d+44)=((!a && b) ^^ u) := by
  obtain ⟨_,p,q⟩ := second a b u
  have r := (h.middle u).2.natural p (by decide) (by decide) (by decide +kernel)
  refine ⟨fun i l => r i (by omega),?_⟩
  rw [show d+44=d+1+↑(43:Nat) by omega,(h.middle u).2.read (by decide),q]

theorem Input.probes (h : Input x d a b) (u v : Bool) :
    path x d u v 63 (d+50)=((!a && b) ^^ u) ∧
    path x d u v 86 (d+44)=result a b u v := by
  constructor
  · change switch (run x 63) (d+50) u (d+50)=_
    simp [switch,h.firstBit.2]
  change switch (run (restart x d u) 23) (d+44) v (d+44)=_
  simp [switch,(h.secondBit u).2,result]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate
