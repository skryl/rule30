import Rule30.LampStopBorrowToggleWriteGate
import Rule30.LampStopBorrowToggleReadHit

/-!
The 28-cell observer remains usable after adding the reset path.
It distinguishes two consecutive activations only if the first was
an ordinary toggle with a high incoming register.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write
set_option Elab.async false
set_option maxHeartbeats 70000000
set_option maxRecDepth 12000

private theorem toErase : ∀s, ∀t : Fin 24,
    Probe.core (pulse true s 0) erased t.val=false := by decide +kernel

private theorem fromErase : ∀s, ∀t : Fin 24,
    Probe.core erased (pulse false s 2) t.val=decide (t.val=3) := by decide +kernel

theorem inside (c : Cmd) (s : Bool) (i : Fin 3) (t : Fin 24) :
    Probe.core (part c s i.castSucc) (part c s i.succ) t.val=true →
      t.val=3 ∧ part c s i.castSucc=erased := by
  rcases c with ⟨_|_,d⟩
  · change Probe.core (pulse d s i.castSucc) (pulse d s i.succ) t.val=true → _
    rw [Probe.inside];simp
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · change Probe.core (pulse true s 0) erased t.val=true → _
    rw [toErase];simp
  · change Probe.core erased (pulse false d 2) t.val=true → _
    rw [fromErase,decide_eq_true_eq]
    exact fun z => ⟨z,rfl⟩
  change Probe.core (pulse false d 2) (pulse false d 3) t.val=true → _
  rw [show Probe.core (pulse false d 2) (pulse false d 3) t.val=false
    from Probe.inside false d 2 t];simp

variable {x : Row} {f : Input} {s : Bool}

theorem locate (h : Fits x (load f s)) (n t : Nat) (l : t<24)
    (e : Probe.Center (run x (24*n+t))) :
    Probe.core (record f s n) (record f s (n+1)) t=true := by
  rw [run_add] at e
  have b : HiddenTile.Strip (run (run x (24*n)) 24) (-23) 24 (record f s (n+1)).bits := by
    rw [←run_add,←Nat.mul_succ]
    exact read h _
  rw [Probe.core,List.all_eq_true]
  intro i a
  have g := List.mem_range.mp a
  apply beq_iff_eq.mpr
  rw [←Watch.read (legal f s n) (read h n) b l g]
  exact e ⟨i,g⟩

theorem center_time (h : Fits x (load f s)) (t : Nat)
    (e : Probe.Center (run x t)) (guard : run x t (-12)=false) : t=96*(t/96) := by
  let k := t/96
  let r : Fin 24 := ⟨t%24,by omega⟩
  have a : r.val=t%24 := rfl
  have b : k=t/96 := rfl
  have u := locate h (t/24) r.val r.isLt (by rwa [a,Nat.div_add_mod])
  by_cases l : t/24=4*k
  · obtain ⟨op,d,w,g⟩ := previous f s k
    rw [l,w,show record f s (4*k+1)=_ from segment f s k 0,
      start,g,Probe.seam op d (f k).launch r,Bool.and_eq_true,decide_eq_true_eq] at u
    omega
  let i : Fin 3 := ⟨t/24-4*k-1,by omega⟩
  have p : i.val=t/24-4*k-1 := rfl
  rw [show t/24=4*k+i.castSucc.val+1 by simp only [Fin.coe_castSucc];omega,
    segment f s k i.castSucc,
    show 4*k+i.castSucc.val+1+1=4*k+i.succ.val+1 by simp;omega,
    segment f s k i.succ] at u
  -- The seven central sites alone can also match three ticks after
  -- an erasure. The very next site differs from the detector then.
  obtain ⟨g,q⟩ := inside (f k) (value f s k) i r u
  have y := read h (t/24)
  rw [show t/24=4*k+i.castSucc.val+1 by simp only [Fin.coe_castSucc];omega,
      segment f s k i.castSucc,q] at y
  have z := HiddenTile.Relay.evolve y 3 8 (by decide)
  change run (run x (24*(4*k+i.castSucc.val+1))) 3 (-12)=true at z
  rw [←run_add,show 24*(4*k+i.castSucc.val+1)+3=t by simp only [Fin.coe_castSucc];omega,
    guard] at z
  contradiction

private theorem localBit (h : Fits x (load f s)) (n : Nat) (i : Fin 28) :
    run x (96*n) (-36+↑i.val)=Probe.bit (record f s (4*n)) (f n).launch i.val := by
  rw [Probe.bit,show 96*n=24*(4*n) by omega]
  split
  · rename_i l
    rw [show -36+↑i.val=(-24:Int)-↑(12-i.val:Nat) by omega,western h _ _ (by omega),
      deck,show 4*n/4=n by omega,
      show phase (4*n)=0 by apply Fin.ext;change 4*n%4=0;omega,operation,start]
    exact Probe.prefix_bits _ ⟨i.val,l⟩
  rw [execute h (4*n) _ (by omega),face,if_neg (by omega),if_pos (by omega),
    show (-36+↑i.val+23:Int).toNat=i.val-13 by omega]

theorem boundary (h : Fits x (load f s)) (n : Nat) :
    Probe.detector.fires (run x (96*n)) ↔
      ∃k,n=k+1 ∧ value f s k=true ∧ f k=⟨false,true⟩ ∧ (f (k+1)).launch=true := by
  rw [Probe.fires]
  simp only [localBit h n]
  cases n with
  | zero =>
    rw [show record f s (4*0)=pulse false s 3 from rfl,Probe.selection]
    simp
  | succ k =>
    rw [show 4*(k+1)=4*k+3+1 by omega,
      show record f s (4*k+3+1)=_ from segment f s k 3]
    have e (c : Cmd) (u v : Bool) :
        (∀i : Fin 28,Probe.bit (part c u 3) v i.val=Probe.marker.testBit i.val) ↔
          u=true ∧ c=⟨false,true⟩ ∧ v=true := by
      rcases c with ⟨_|_,_|_⟩ <;> simp [part,initial,Probe.selection]
    rw [e]
    exact ⟨fun z => ⟨_,rfl,z⟩,fun ⟨j,g,z⟩ => by cases g;exact z⟩

theorem match_time (h : Fits x (load f s)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k,t=96*(k+1) ∧ value f s k=true ∧ f k=⟨false,true⟩ ∧ (f (k+1)).launch=true := by
  constructor
  · intro e
    have q := center_time h t (Probe.center e) ((Probe.fires _).mp e 24)
    rw [q,boundary h] at e
    obtain ⟨k,l,w⟩ := e
    exact ⟨k,by omega,w⟩
  rintro ⟨k,rfl,w⟩
  exact (boundary h _).mpr ⟨k,rfl,w⟩

end Rule30.LampStop.Borrow.Toggle.Write
