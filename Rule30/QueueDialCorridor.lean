import Rule30.QueueDialRangeResult

/-!
A high inside the intact Canal medium can veto a packet still
farther east. Arbitrarily many different ticks on one right-moving
ray can do so, while the incoming packet needs no schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
open Tower.Sentry.Canal

variable {x : Row} {b : Int} {p : Nat}

theorem links (w : Lower x b p) (n : Nat) : Lower x (b-41*↑n) (p+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega]
    exact ih.west

theorem intact (w : Tower.Sentry.Canal.Pulse x b) (n t : Nat) (h : t≤129*n) :
    Lower (run x t) (b-41*↑n) (11+n+t) := by
  induction t with
  | zero => exact links w.1 n
  | succ t ih =>
    exact (ih (by omega)).next ((w.arrival n).1.2 t (by omega))

theorem high (h : Lower x (b+41) 0) :
    x (b+6)=true ∧ Locked (Tower.trial x (b+6) false) b 1 := by
  constructor
  · rw [show b+6=b+41-↑(35:Nat) by omega,h]
    decide +kernel
  refine ⟨?_,1734,by decide,?_⟩
  · intro i
    have u := h.west
    rw [show b+41-41=b by omega] at u
    rw [Tower.trial,if_neg (by omega),u]
  have u : ∀ i:Fin 11, (if i.val=5 then false else Tower.Sentry.Canal.ground 0 (40-i.val))=
      (1734:Nat).testBit i.val := by decide +kernel
  intro i l
  simp only [Tower.trial,show b+1+↑i=b+6 ↔ i=5 by omega]
  have q := u ⟨i,l⟩
  dsimp only at q
  rw [show b+1+↑i=b+41-↑(40-i:Nat) by omega,h]
  exact q.symm

theorem low (h : Lower x (b+41) 12) :
    x (b+7)=false ∧ Locked (Tower.trial x (b+7) true) b 0 := by
  constructor
  · rw [show b+7=b+41-↑(34:Nat) by omega,h]
    decide +kernel
  refine ⟨?_,732,by decide,?_⟩
  · intro i
    have u := h.west
    rw [show b+41-41=b by omega] at u
    rw [Tower.trial,if_neg (by omega)]
    exact u.phase (u:=0) (by decide) i
  have u : ∀ i:Fin 11, (if i.val=6 then true else Tower.Sentry.Canal.ground 12 (40-i.val))=
      (732:Nat).testBit i.val := by decide +kernel
  intro i l
  simp only [Tower.trial,show b+1+↑i=b+7 ↔ i=6 by omega]
  have q := u ⟨i,l⟩
  dsimp only at q
  rw [show b+1+↑i=b+41-↑(40-i:Nat) by omega,h]
  exact q.symm

/-- Later offsets carry earlier dates. Each step shifts the
physical station by 533 cells and the date by 533 ticks. -/
def firstLink (d : Nat) := 13*(d/1066)+13+(d+3)%13
def distance (d k : Nat) := firstLink d+13*k
def elapsed (d k : Nat) := d+6-41*distance d k
def deep (d k : Nat) := 5000+1066*k≤d

variable (d k : Nat)

theorem valid (h : deep d k) :
    1≤distance d k ∧
    elapsed d k + 41*distance d k=d+6 ∧
    elapsed d k≤129*(distance d k-1) ∧
    (11+distance d k-1+elapsed d k)%13=0 := by
  unfold deep at h
  unfold elapsed distance firstLink
  omega

theorem dates (h : deep d k) :
    elapsed d k + 533*k=elapsed d 0 := by
  have a := (valid d k h).2.1
  have g := (valid d 0 (by unfold deep at *;omega)).2.1
  unfold distance at a g
  omega

def socket (b : Int) (d k : Nat) := b-41*↑(distance d k)
def cut (x : Row) (b : Int) (d k : Nat) :=
  Tower.trial (run x (elapsed d k)) (socket b d k+6) false

theorem reaches (h : deep d k) :
    b-↑d+↑(elapsed d k)=socket b d k+6 := by
  have a := (valid d k h).2.1
  unfold socket
  omega

theorem veto (w : Tower.Sentry.Canal.Pulse x b) (h : deep d k) :
    run x (elapsed d k) (b-↑d+↑(elapsed d k))=true ∧
    Off (cut x b d k) (socket b d k) := by
  obtain ⟨a,_,u,f⟩ := valid d k h
  have r := intact w (distance d k-1) (elapsed d k) u
  rw [show b-41*↑(distance d k-1:Nat)=socket b d k+41 by unfold socket;omega] at r
  have q := high (r.phase (u:=0) (by omega))
  rw [reaches d k h]
  exact ⟨q.1,q.2.forever⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
