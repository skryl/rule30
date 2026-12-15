import Rule30.ForwardLoomToggleReceive

/-! Observe one fixed alarm at every ordinary tick. A timely packet
must have the correct carried state. A late packet is permanently
excluded even if its upper continuation is arbitrary. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare

variable {x : Row} {n d k : Nat} {b : Bool}

def aligned (n d : Nat) := (38-13*↑n+39*↑d:Int)%143=116

theorem track (h : Armed x (site n)) (t : Nat) (i : Int) (hi : i<site n)
    (g : ∀ j : Nat, ↑j<↑t+2*i+1 → ¬lit (run x j)) :
    run x t i=bit (38-13*↑n+39*↑t+i) := by
  by_cases v : ∀ j≤t/11, ¬release x (site n) j
  · have q := ((h.hold v).prefix (t%11) (by omega)).1
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at q
    rw [q _ hi]
    apply same
    dsimp [site]
    omega
  have z : ∃ j, j≤t/11 ∧ release x (site n) j := by
    apply Classical.byContradiction
    intro no
    exact v (fun j a r => no ⟨j,a,r⟩)
  obtain ⟨j,v,r⟩ := z
  obtain ⟨p,f⟩ := earliest ⟨j,r⟩
  have bound : p≤j := Nat.le_of_not_lt (fun a => f.2 _ a r)
  have rem : ↑t+2*i+1≤↑(11*p+flightTime n:Nat) :=
    Int.le_of_not_gt (fun a => g _ a (h.report f).1)
  have y := ((h.start f).run (t-11*p)).1
  rw [←run_add,show 11*p+(t-11*p)=t by omega] at y
  rw [y _ (by dsimp [center,site];dsimp [flightTime] at rem;omega)]
  apply same
  dsimp [site,phase,center]
  omega

theorem field (h : Armed x (site n)) (a : aligned n d)
    (g : ∀ j<d+16, ¬lit (run x j)) (s : Nat) (hs : s<d) : Clear (run x s) (d-s) := by
  intro i hi
  rw [track h s i (by dsimp [site];omega) (fun j hj => g j (by omega)),plain]
  apply same
  dsimp [aligned] at a
  omega

theorem deliver (p : ∀ s<d, Clear (run x s) (d-s)) :
    run (join x d) d=join (run x d) 0 ∧ ∀ s<d, ¬lit (run (join x d) s) := by
  refine ⟨by rw [countdown (by omega) p,Nat.sub_self],?_⟩
  intro s hs
  rw [countdown (by omega) (fun t ht => p t (by omega))]
  exact (p s hs).dark

theorem delivered (p : ∀ s<d, Clear (run x s) (d-s)) (g : ¬rings (join (run x d) 0)) :
    ¬rings (join x d) := by
  rintro ⟨t,f⟩
  by_cases e : t<d
  · exact (deliver p).2 _ e f
  rw [show t=d+(t-d) by omega,run_add,(deliver p).1] at f
  exact g ⟨_,f⟩

theorem timely (p : ∀ s<d, Clear (run x s) (d-s)) (q : Packet (run x d) 0 b) :
    (b=false → first (join x d) (d+16)) ∧ (b=true → ¬rings (join x d)) := by
  constructor
  · intro e
    rw [e] at q
    apply first.shift _ (deliver p).2
    rw [(deliver p).1]
    exact acceptPacket q
  intro e
  rw [e] at q
  exact delivered p (rejectPacket q)

theorem late (h : Armed x (site n)) (hn : 0<n) (p : Nat)
    (a : aligned n (p+d)) (g : ∀ j<p+d+31, ¬lit (run x j)) :
    ¬rings (join (run x p) d) := by
  apply delivered
  · intro s hs
    rw [←run_add,show d-s=p+d-(p+s) by omega]
    exact field h a (fun j hj => g j (by omega)) _ (by omega)
  apply rejectQuiet
  intro i hi
  rw [←run_add,track h _ i (by dsimp [site];omega) (fun j hj => g j (by omega)),plain]
  apply same
  dsimp [aligned] at a
  omega

theorem Packet.travel (h : Packet x (n+k) b) : Packet (run x (26*k)) n (b ^^ mark k) := by
  induction k generalizing n with
  | zero =>
    rw [show mark 0=false by decide,Bool.xor_false]
    exact h
  | succ k ih =>
    rw [show n+(k+1)=n+1+k by omega] at h
    have u := (ih h).next
    rw [show mark (k+1)=(!mark k) by unfold mark;apply Bool.eq_iff_iff.mpr;simp;omega]
    rw [Nat.mul_succ,run_add]
    rw [show (b ^^ (!mark k))=(!(b ^^ mark k)) by cases b <;> cases mark k <;> decide]
    exact u

theorem Packet.test (h : Packet x n b) :
    (b=mark n → first (join x (26*n)) (26*n+16)) ∧
    (b≠mark n → ¬rings (join x (26*n))) := by
  have p (s : Nat) (hs : s<26*n) : Clear (run x s) (26*n-s) := by
    intro i hi
    rw [(h.wave.run s).1 i (by dsimp [site,center];omega),plain]
    apply same
    dsimp [phase,center,site]
    omega
  have q : Packet x (0+n) b := by simpa using h
  have k := timely p q.travel
  constructor
  · intro a
    exact k.1 (by rw [a];cases mark n <;> decide)
  intro a
  exact k.2 (by cases b <;> cases e : mark n <;> simp_all)

end Rule30.ForwardLoom.Toggle
