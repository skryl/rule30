import Rule30.CompassAbacusPower

/-!
Exact ordinary tick of the existing marked Queue trial. All the
nested command checks are still required to certify this date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

open Queue (launch panel install phase data production)
open ForwardTandem (opening)

theorem markCost (p : CTS.Program) (j mark a : Nat) (w : Word)
    (h : Queue.markedAt p.size (data p).length mark (install p j w) a=true) :
    a=2^j := by
  simp only [Queue.markedAt,(Queue.hardware ..).1,Queue.anyBound,
    Bool.and_eq_true,Queue.Panel.readPop] at h
  obtain ⟨_,_,_,f⟩ := h
  cases w with
  | nil =>
    have := ((panel p).uniquePop f ((panel p).endMark j)).2.1
    contradiction
  | cons b w =>
    obtain ⟨_,g,rfl⟩ := (panel p).uniquePop f ((panel p).symbol j b w)
    rw [←Option.some.inj g]
    rfl

def state (p : CTS.Program) (n : Nat) (w : Word) : CTS.Config p :=
  ⟨Queue.phase p (3*n),w⟩

theorem following (p : CTS.Program) (n : Nat) (b : Bool) (w : Word) :
    CTS.next (state p n (b::w))=state p (n+1) (w++production p (3*n) b) := by
  rw [state,state,Nat.mul_succ]
  cases b <;> simp [CTS.next,production] <;> exact Fin.ext (Queue.rotation ..)

theorem deadline (p : CTS.Program) (mark n m t : Nat) (w : Word)
    (f : Queue.atStep p.size (data p).length mark m (install p (3*n) w) t=true) :
    (panel p).P*launch (3*n) w+t=
      (panel p).P*opening (n+m) (iterateSource CTS.next (state p n w) m).tape := by
  induction m generalizing n w t with
  | zero =>
    simp only [Queue.atStep,Queue.anyBound,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨a,_,⟨_,rfl⟩,h⟩ := f
    rw [markCost _ _ _ _ _ h]
    exact (Nat.mul_add (panel p).P (launch (3*n) w) (2^(3*n))).symm
  | succ m ih =>
    have st : Queue.State (state p n w) (install p (3*n) w) := ⟨3*n,rfl,rfl⟩
    simp only [Queue.atStep,Queue.anyBound,Bool.and_eq_true,decide_eq_true_eq,Queue.checked st] at f
    obtain ⟨a,_,⟨⟨_,v⟩,g⟩,u⟩ := f
    cases w with
    | nil => have := ((Queue.last ..).mp g).1;contradiction
    | cons b w =>
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp g
      change Queue.atStep _ _ _ m
        ((panel p).after (install p (3*n) (b::w)) (Queue.cost p (3*n) b w)) _=true at u
      rw [Queue.result,←Nat.mul_succ] at u
      have z := ih _ _ _ u
      rw [iterateSource,following,show n+(m+1)=n+1+m by omega,←z,
        Nat.mul_succ,←(Queue.crossed ..).2,Nat.mul_add]
      change (panel p).P*Queue.cost p (3*n) b w≤t at v
      change (panel p).P*launch (3*n) (b::w)+t=
        _+(t-(panel p).P*Queue.cost p (3*n) b w)
      omega

def check (p : Program) (s : State) (n t : Nat) :=
  Queue.atStep (period p) (header p) (period p-1) n (row p s) t=true

def elapsed (p : Program) (s : State) (n t : Nat) :=
  (panel (compile p)).P*origin p s+t=(panel (compile p)).P*8^(n+1)

theorem timely (p : Program) (s : State) (n t : Nat) :
    check p s n t ↔ Segment (initial p s) (terminal p) n ∧ elapsed p s n t := by
  have r : signal (trace p s n) ↔ ∃ t, check p s n t := by
    rw [←designated]
    exact Queue.markedStep (p:=target p) (Queue.ready ..) n
  have d : ∀ t, check p s n t → elapsed p s n t := by
    intro t h
    have g := identify _ _ _ (.inl (r.mpr ⟨t,h⟩))
    have a := (power p s n _).mpr ⟨g,rfl⟩
    rw [check,row,Queue.encoded] at h
    have y := deadline (compile p) (period p-1) 0 n t (input p s) h
    have b : state (compile p) 0 (input p s)=initial p s := by
      simp [state,initial,CTS.initial,Queue.phase]
    rw [Nat.zero_add,b] at y
    rw [elapsed,←a]
    exact y
  constructor
  · intro g
    exact ⟨identify _ _ _ (.inl (r.mpr ⟨t,g⟩)),d _ g⟩
  rintro ⟨g,h⟩
  obtain ⟨u,y⟩ := r.mp (by rw [trace,g.reach];exact terminalSignal p)
  have z := d u y
  have : t=u := Nat.add_left_cancel (h.trans z.symm)
  exact this.symm ▸ y

end Rule30.Rotor.Front.Pair.Compass.Abacus
