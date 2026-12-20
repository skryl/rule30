import Rule30.LampStopBorrowToggleWatchRun

/-!
A second stationary pattern. Its seven central sites are only seen
at the start of an instruction. The full word additionally selects
a transition between two successive toggles with a high initial bit.
-/
namespace Rule30.LampStop.Borrow.Toggle.Probe
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

def marker := (0x219e354 : Nat)
def detector : Detector := ⟨-36,List.ofFn (fun i : Fin 28 => marker.testBit i.val),by decide⟩

theorem fires (x : Row) : detector.fires x ↔
    ∀i : Fin 28, x (-36+↑i.val)=marker.testBit i.val := by
  have z : ∀i : Fin detector.pattern.length,
      detector.pattern.get i=marker.testBit i.val := by decide +kernel
  exact ⟨fun h i => (h i).trans (z i),fun h i => (h i).trans (z i).symm⟩

private def core (a b : Word) (t : Nat) :=
  (List.range 7).all fun j => Watch.sensor a b t j == (12:Nat).testBit j

private theorem inside : ∀op s, ∀i : Fin 3, ∀t : Fin 24,
    core (pulse op s i.castSucc) (pulse op s i.succ) t.val=false := by decide +kernel

private theorem seam : ∀u s op, ∀t : Fin 24,
    core (pulse u s 3) (pulse op (s ^^ u) 0) t.val=
      (decide (t.val=0) && !(s ^^ u)) := by decide +kernel

variable {x : Row} {f : Program} {s : Bool}

def Center (x : Row) := ∀j : Fin 7,x (-19+↑j.val)=(12:Nat).testBit j.val

theorem center {y : Row} (e : detector.fires y) : Center y := by
  intro i
  have q := (fires _).mp e ⟨i.val+17,by omega⟩
  have k : ∀i : Fin 7,marker.testBit (i.val+17)=(12:Nat).testBit i.val := by decide +kernel
  simpa only [show -36+↑(i.val+17:Nat)= -19+↑i.val by omega,k i] using q

private theorem locate (h : Fits x (board f s)) (n t : Nat) (l : t<24)
    (e : Center (run x (24*n+t))) :
    core (record f s n) (record f s (n+1)) t=true := by
  rw [run_add] at e
  have b : HiddenTile.Strip (run (run x (24*n)) 24) (-23) 24 (record f s (n+1)).bits := by
    rw [←run_add,←Nat.mul_succ]
    exact Toggle.read h _
  rw [core,List.all_eq_true]
  intro i a
  have g := List.mem_range.mp a
  apply beq_iff_eq.mpr
  rw [←Watch.read (legal f s n) (Toggle.read h n) b l g]
  exact e ⟨i,g⟩

theorem center_time (h : Fits x (board f s)) (t : Nat)
    (e : Center (run x t)) : t=96*(t/96) := by
  let k := t/96
  let r : Fin 24 := ⟨t%24,by omega⟩
  have a : r.val=t%24 := rfl
  have b : k=t/96 := rfl
  have u := locate h (t/24) r.val r.isLt (by rwa [a,Nat.div_add_mod])
  by_cases l : t/24=4*k
  · obtain ⟨op,d,w,g⟩ := Watch.previous f s k
    rw [l,w,show record f s (4*k+1)=pulse (f k) (value f s k) 0 from
      Watch.next_record f s k 0,g,seam op d (f k) r,Bool.and_eq_true,decide_eq_true_eq] at u
    omega
  let i : Fin 3 := ⟨t/24-4*k-1,by omega⟩
  have p : i.val=t/24-4*k-1 := rfl
  rw [show t/24=4*k+i.castSucc.val+1 by simp only [Fin.coe_castSucc];omega,
    Watch.next_record f s k i.castSucc,
    show 4*k+i.castSucc.val+1+1=4*k+i.succ.val+1 by simp;omega,
    Watch.next_record f s k i.succ,inside (f k) (value f s k) i r] at u
  contradiction

theorem on_time (h : Fits x (board f s)) (t : Nat)
    (e : detector.fires (run x t)) : t=96*(t/96) := center_time h t (center e)

end Rule30.LampStop.Borrow.Toggle.Probe
