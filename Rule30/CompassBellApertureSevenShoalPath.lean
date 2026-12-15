import Rule30.CompassBellApertureSevenShoalCode

/-!
At every binary boundary recover the complete command-machine row.
The two clocks need no external coordination. The correspondence
continues after a hit, even if later west cells lose the old mask.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Tag (Bits)
open Well (Fires)

def requestAt (s : Row) := !s 0 && (s 1 || !s 2)
def mark (v : Bits) (i : Nat) := table.Mark (states v i)
def readAt (v : Bits) (i : Nat) (x : Int) := snapshot (states v i).tape (x+1)

structure Path (v : Bits) (s : Row) (h r : Nat → Nat) : Prop where
  begin : h 0=0
  order : ∀ i j,i<j → r i<r j
  span : ∀ i,h i≤r i ∧ r i<h (i+1)
  frame : ∀ i,states v (h i)=start (states v (h i)).tape
  exact : ∀ i,readAt v (h i)=run s i
  issue : ∀ i,requestAt (run s i)=true →
    v.length≤r i ∧ h i+(states v (h i)).tape.length≤r i ∧ h i+2^i≤r i ∧
    Fires (machine control) (run s i 1) (states v (r i)) ∧
    (states v (r i)).phase.val=(run s i 1).toNat
  signals : ∀ i,mark v i ↔ ∃ t,i=r t ∧ alarm.fires (run s t)

variable {k : Nat} {cs : List Nat} {x : Nat}

theorem Legal.running (u : Legal k cs x) :
    ∃ h r,Path (input k cs x) (launch cs x) h r ∧
      Schedule control (installed cs x) (length cs) (extent cs x) k h r := by
  obtain ⟨h,r,q⟩ := (fit _ _ u.paired).everyTick u.large
  have y : states (input k cs x)=trace control (installed cs x) (length cs) (extent cs x) k := by
    rw [states,initial]
  refine ⟨h,r,⟨q.1,q.order,fun i => ⟨(q.2.2 i).1,(q.2.2 i).2.1⟩,?_,?_,?_,?_⟩,q⟩
  · intro i
    rw [y,q.2.1 i]
    exact table.initial _
  · intro i
    have a := ((fit _ _ u.paired).runAll u.large i).1.snapshot (k+i)
    funext j
    rw [readAt,y,q.2.1 i]
    change snapshot (raw _ _ _ _ _) _=_
    rw [a,installed,moved,shift,Int.add_sub_cancel]
  · intro i g
    have b : query control (run (installed cs x) i)=true := by
      rw [installed,moved]
      exact g
    obtain ⟨l,m,n,p,a⟩ := (q.2.2 i).2.2.2.1 b
    rw [installed,moved] at p a
    rw [y]
    have z : 2^i≤2^(k+i) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨l,n,Nat.le_trans (Nat.add_le_add_left z _) m,p,a⟩
  intro i
  rw [mark,y,q.hits]
  apply exists_congr
  intro t
  rw [installed,moved,sight]

theorem Legal.path (u : Legal k cs x) :
    ∃ h r,Path (input k cs x) (launch cs x) h r := by
  obtain ⟨h,r,p,_⟩ := u.running
  exact ⟨h,r,p⟩

variable {v : Bits} {h r : Nat → Nat} {s : Row}

def First (v : Bits) (i : Nat) := mark v i ∧ ∀ j<i, ¬mark v j

theorem Path.impulse (p : Path v s h r) {t : Nat} (u : Control.First s t) :
    First v (r t) := by
  refine ⟨(p.signals _).mpr ⟨t,rfl,u.1⟩,?_⟩
  intro j l b
  obtain ⟨i,rfl,e⟩ := (p.signals _).mp b
  apply u.2 _ _ e
  rcases Nat.lt_trichotomy i t with a|a|a
  · exact a
  · rw [a] at l;omega
  have := p.order _ _ a
  omega

theorem Path.blank (p : Path v s h r) {i : Nat}
    (g : run s i 0=false ∧ run s i 1=false ∧ run s i 2=false) :
    v.length≤r i ∧ h i+(states v (h i)).tape.length≤r i ∧
      Fires (machine control) false (states v (r i)) := by
  obtain ⟨a,b,_,c,_⟩ := p.issue i (by simp [requestAt,g.1,g.2.1,g.2.2])
  rw [g.2.1] at c
  exact ⟨a,b,c⟩

theorem Path.correct (p : Path v s h r) : reaches v ↔ alarm.eventually s := by
  constructor
  · rintro ⟨i,u⟩
    obtain ⟨t,_,a⟩ := (p.signals i).mp u
    exact ⟨t,a⟩
  rintro ⟨t,u⟩
  exact ⟨_,(p.signals _).mpr ⟨t,rfl,u⟩⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
