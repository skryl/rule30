import Rule30.BobbinRelayRailCapacity

/-!
Every historical register has a contact that can redirect the next
fresh register. The intervention is made when the history is replayed,
after all L registers have already been generated. The number of
intervening instructions is arbitrary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Recall
open RingScan
set_option Elab.async false

def atDepth (L j : Nat) := date (width L) (3*j)
def atSite (L j : Nat) : Int := ↑(atDepth L j)-↑(36*j+16 : Nat)
def change (x : Row) (L j : Nat) :=
  Rec.trial x (atDepth L j) (atSite L j) (!run x (atDepth L j) (atSite L j))

variable {L j : Nat}

theorem order (l : j≤L) :
    atDepth L j=time L+3*(L-j) ∧ atDepth L j<time (L+1) := by
  have h : width L<2^width L := Nat.lt_two_pow_self
  have g : width L<width (L+1) := by unfold width;omega
  have a := (Rec.elapsed dark _ _ (3*j) (3*(L-j+1)) 0
    (by unfold width;omega) g (by unfold width;omega)).1
  rw [show 3*j+3*(L-j+1)=3*(L+1) by omega] at a
  refine ⟨?_,a⟩
  unfold atDepth time date width at *
  omega

theorem raw (a : State) (f : Program) (l : j≤L) :
    run (row (seed a f)) (atDepth L j) (atSite L j)=(bits (value a f j)).2.2 := by
  have e := observe (seed a f) (width L) (3*j) (36*j+16)
    (by unfold width;omega) (by unfold width;omega)
  rw [atTime,Cascade.frame,Int.zero_add] at e
  exact e.trans (congrArg (fun r : Bits => r.2.2) (running a f j).1.view)

theorem single (x : Row) (L j : Nat) (i : Int) :
    change x L j i≠run x (atDepth L j) i ↔ i=atSite L j := by
  by_cases h : i=atSite L j
  · subst i;simp [change,Rec.trial]
  simp [change,Rec.trial,h]

theorem place (x : Tape) (l : j≤L) (i : Nat) (hi : i<width L) :
    run (change (row x) L j) (time (L+1)-atDepth L j) (↑(time (L+1))-↑i) =
    passes (flip (passes x (3*j)) (36*j+16)) (3*(L-j+1)) i := by
  let v := !run (row x) (atDepth L j) (atSite L j)
  have e (r : Nat) (hr : r<width L) :
      run (row x) (atDepth L j) (↑(atDepth L j)-↑r)=passes x (3*j) r := by
    simpa only [atTime,Cascade.frame,Int.zero_add,atDepth] using
      observe x (width L) (3*j) r (by unfold width;omega) hr
  have eq (r : Nat) (hr : r<width L) :
      Rec.edited x (36*j+16) (atDepth L j) v r=flip (passes x (3*j)) (36*j+16) r := by
    rw [Rec.edited,replace,flip,replace,atTime,Cascade.frame,Int.zero_add,
      e _ hr,show v=(!passes x (3*j) (36*j+16)) from
        congrArg Bool.not (e _ (by unfold width;omega))]
  have h := (Rec.elapsed (Rec.edited x (36*j+16) (atDepth L j) v) (width L)
    (width (L+1)) (3*j) (3*(L-j+1)) i (by unfold width;omega) (by unfold width;omega) hi).2
  rw [show 3*j+3*(L-j+1)=3*(L+1) by omega] at h
  exact (Rec.placed x (36*j+16) (atDepth L j) v (time (L+1)) i
    (Nat.le_of_lt (order l).2)).symm.trans (h.trans (Rec.equalPasses eq _ _ hi))

theorem changed (a : State) (f : Program) (l : j≤L) :
    monitor (change (row (seed a f)) L j) (L+1) (time (L+1)-atDepth L j)=
      bits (update f j (redirect (value a f j)) (L-j+1)) := by
  have e := ((running a f j).switched.many (L-j)).1.view
  have shifted (k : Nat) (v : State) :
      update f (j+1) (act (f j) v) k=update f j v (k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [update,ih,show j+1+k=j+(k+1) by omega];rfl
  rw [shifted,←passes_add,show 3+3*(L-j)=3*(L-j+1) by omega,
    show j+1+(L-j)=L+1 by omega] at e
  rw [monitor,site,site,site,place _ l _ (by unfold width;omega),
    place _ l _ (by unfold width;omega),place _ l _ (by unfold width;omega)]
  exact e

theorem faithful (f : Program) (j : Nat) (a c : State) (k : Nat) :
    update f j a k=update f j c k → a=c := by
  induction k with
  | zero => exact id
  | succ k ih =>
    rw [update,update]
    exact fun e => ih (Rail.faithful _ _ _ e)

theorem continuation (a : State) (f : Program) (j k : Nat) :
    value a f (j+k)=update f j (value a f j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,show value a f (j+k+1)=act (f (j+k)) (value a f (j+k)) by
      rw [value,update,Nat.zero_add];rfl,ih,update]

theorem essential (a : State) (f : Program) (l : j≤L) :
    monitor (change (row (seed a f)) L j) (L+1) (time (L+1)-atDepth L j) ≠
      monitor (row (seed a f)) (L+1) (time (L+1)) := by
  have e := continuation a f j (L-j+1)
  rw [show j+(L-j+1)=L+1 by omega] at e
  rw [changed a f l,Rail.raw,e]
  exact fun h => toggled _ (faithful _ _ _ _ _ (separate _ _ h))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Recall
