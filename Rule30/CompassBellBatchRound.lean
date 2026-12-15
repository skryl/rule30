import Rule30.CompassBellApertureHalve
import Rule30.CompassBellApertureXor

/-!
Read an arbitrary list of two-field records in one tag generation.
Every successful comparison sends a fresh record to the back.
The end of the first failing record is marked, even with an
arbitrary unread suffix and earlier writes behind it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

abbrev Counts := List (Nat × Nat)

def queues : Counts → Bits
  | [] => []
  | (m,n)::ps => queue m n ++ queues ps

def half (p : Nat × Nat) := (p.1/2,p.2/2)
def low (v : Nat) : Bool := decide (v%2=1)
def probe (p : Nat × Nat) : Xor.Pair := ⟨low p.1, low p.2, span p.1 p.2⟩
def scan (ps : Counts) := ps.map probe

def Hit (xs : List Xor.Pair) (j : Nat) : Prop :=
  ∃ u x v, xs=u++x::v ∧ Xor.Quiet u ∧ x.a≠x.b ∧ 4≤x.pad ∧ j=Xor.duration u+x.pad-1

theorem Hit.later {ys : List Xor.Pair} {j : Nat} (p : Hit ys j)
    (xs : List Xor.Pair) (h : Xor.Quiet xs) :
    Hit (xs++ys) (Xor.duration xs+j) := by
  obtain ⟨u,x,v,rfl,g,b,k,rfl⟩ := p
  refine ⟨xs++u,x,v,by rw [List.append_assoc],(Xor.quiet_append ..).mpr ⟨h,g⟩,b,k,?_⟩
  rw [Xor.append]
  omega

theorem Hit.before {xs : List Xor.Pair} {j : Nat} (p : Hit xs j)
    (ys : List Xor.Pair) : Hit (xs++ys) j := by
  obtain ⟨u,x,v,rfl,g,b,k,rfl⟩ := p
  exact ⟨u,x,v++ys,by simp only [List.append_assoc,List.cons_append],g,b,k,rfl⟩

theorem scan_size (ps : Counts) : Xor.duration (scan ps)=(queues ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨m,n⟩ := p
    rw [show scan ((m,n)::ps)=probe (m,n)::scan ps from rfl,Xor.cons,ih,
      queues,List.length_append,length]
    rfl

theorem scan_valid (ps : Counts) : Xor.Valid (scan ps) := by
  intro x hx
  obtain ⟨⟨m,n⟩,_,rfl⟩ := List.mem_map.mp hx
  change 4≤3*(m+n+2)
  omega

theorem digit (m n : Nat) : low m=low n ↔ m%2=n%2 := by
  simp [low]
  omega

theorem scan_quiet (ps : Counts) :
    Xor.Quiet (scan ps) ↔ ∀ p∈ps, p.1%2=p.2%2 := by
  constructor
  · intro h p m
    exact (digit p.1 p.2).mp (h _ (List.mem_map.mpr ⟨p,m,rfl⟩))
  intro h x m
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp m
  exact (digit p.1 p.2).mpr (h p e)

theorem requeue (ps : Counts) (h : Xor.Quiet (scan ps)) :
    Reads 0 (queues ps) 0 (queues (ps.map half)) := by
  induction ps with
  | nil => exact empty _
  | cons p ps ih =>
    obtain ⟨m,n⟩ := p
    rw [show scan ((m,n)::ps)=probe (m,n)::scan ps from rfl,Xor.quiet_cons] at h
    exact (sameReads m n ((digit m n).mp h.1)).join (ih h.2)

theorem fail (ps : Counts) (h : ¬Xor.Quiet (scan ps)) :
    ∃ j, Hit (scan ps) j ∧ ∀ w, FirstMark (start (queues ps++w)) j := by
  induction ps with
  | nil => exact (h (by simp [Xor.Quiet,scan])).elim
  | cons p ps ih =>
    obtain ⟨m,n⟩ := p
    rw [show scan ((m,n)::ps)=probe (m,n)::scan ps from rfl] at h ⊢
    rw [Xor.quiet_cons] at h
    by_cases b : low m=low n
    · obtain ⟨j,u,r⟩ := ih (fun s => h ⟨b,s⟩)
      have q : Xor.Quiet [probe (m,n)] := by
        rw [Xor.quiet_cons]
        exact ⟨b,by simp [Xor.Quiet]⟩
      refine ⟨span m n+j,u.later _ q,?_⟩
      intro w
      rw [queues,List.append_assoc,←length]
      have g := (sameReads m n ((digit m n).mp b)) (queues ps++w)
      rw [List.append_assoc (queues ps)] at g
      exact g.transfer (r _)
    obtain ⟨v,p⟩ := differentReads m n (mt (digit _ _).mpr b)
    refine ⟨span m n-1,⟨[],probe (m,n),scan ps,rfl,by simp [Xor.Quiet],b,by change 4≤3*(m+n+2);omega,?_⟩,?_⟩
    · simp [probe,Xor.duration]
    intro w
    have l := length m n
    rw [queue,List.length_append,show stop.length=3 from rfl] at l
    rw [queues,queue,List.append_assoc,List.append_assoc,
      show span m n-1=(front m n).length+2 by omega]
    have c := p (stop++(queues ps++w))
    rw [List.append_assoc stop] at c
    exact c.transfer (rings _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
