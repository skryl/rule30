import Rule30.DoubleRelayDuetFifo

/-!
On one fixed source, all four pairs recur. The two literal cells
written by the arithmetic unit become the next two singleton writes
and then the next input of that unit. This persists after an edit,
even if the east of the current guard is discarded.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet.Count
set_option Elab.async false

def route : Renew.Route := fun z => some (update z)
def value (z : Bits) : Nat → Bits
  | 0 => z
  | n+1 => update (value z n)
def readback (s : Supply) (x : Row) (n : Nat) :=
  writes (run x (stepTime s*n)) (false,false)

variable {s : Supply} {x : Row} {k a : Nat} {z : Bits}

theorem spin (z : Bits) (k : Nat) : Renew.spin route z k=some (value z k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Renew.spin,ih];rfl

theorem fourth (z : Bits) (k : Nat) : value z (k+4)=value z k := by
  have e (w : Bits) : update (update (update (update w)))=w := by
    cases w;decide +revert +kernel
  exact e (value z k)

theorem different (z : Bits) (k : Nat) (i j : Fin 4) :
    value z (k+i.val)=value z (k+j.val) ↔ i=j := by
  have l (n : Nat) : value z (k+n)=value (value z k) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,value,ih,value]
  have c (u : Bits) (a b : Fin 4) : value u a.val=value u b.val ↔ a=b := by
    cases u;decide +revert +kernel
  rw [l,l]
  exact c _ _ _

theorem destination (v : Bits) : (stage route).dest v=send entry (some v) := by
  change send entry (some (update (previous v)))=_
  rw [(reverse v).2]

theorem quiet (s : Supply) (z : Bits) (t : Nat) :
    ¬(Flash.alarm 27 0).fires (run (row s route z) t) := by
  simp [detector,spin]

theorem feedback (s : Supply) (z : Bits) (k : Nat) :
    let x := row s route z
    let old := Ring.writes s x k
    let fresh := digits (newRow s x k)
    old=value z k ∧ pair (oldRow s x k)=old ∧ fresh=update old ∧
      Ring.writes s x (k+1)=fresh ∧ pair (oldRow s x (k+1))=fresh ∧
      digits (newRow s x (k+1))=update fresh := by
  dsimp only
  rw [generated s (spin z k),generated s (spin z (k+1)),(oldCut s (spin z k)).2,
    (oldCut s (spin z (k+1))).2,(newCut s (spin z k)).2,(newCut s (spin z (k+1))).2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read (u : Slot s route k 0 (some z) x) (n : Nat) : readback s x n=value z n := by
  have l := u.future n
  rw [spin] at l
  rw [readback,(l.two _).1]
  simp [masked]

theorem future (u : Return s route k a x z) (l : a≤884) (n : Nat) :
    readback s (run x (7807-a)) n=value (update z) n :=
  read (k:=k+1) (u.restart l) n

theorem rawInput (u : Open x ((stage route).lower (rest s route k))) (n : Nat) :
    readback s (run x 7134) n=value (update (pair x)) n := future u.send (by decide) n

theorem rawOutput (u : Written x ((stage route).after (rest s route k))) (n : Nat) :
    readback s (run x 7118) n=value (digits x) n := by
  have h := future u.returned (by decide) n
  rw [(reverse _).2] at h
  exact h

theorem edited (s : Supply) (z wanted : Bits) (k n : Nat) :
    let x := slot s (row s route z) k 0
    let m := masked (value z k) wanted
    let b := run (wait s (through x m)) 16
    writes x m=wanted ∧ digits b=update wanted ∧
      readback s (run b 7118) n=value (update wanted) n := by
  obtain ⟨a,_,_,_,_,u,d,_⟩ := intervened s (spin z k) wanted
  have g := rawOutput u n
  rw [d] at g
  exact ⟨a,d,g⟩

theorem outgoing (s : Supply) (z wanted : Bits) (k n : Nat) :
    let b := write (newRow s (row s route z) k) (-320) wanted
    readback s (run b 7118) n=value wanted n := by
  have g := future ((newCut s (spin z k)).1.replace wanted) (by decide) n
  rw [(reverse wanted).2] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet.Count
