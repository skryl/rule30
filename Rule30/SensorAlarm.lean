import Rule30.SensorPhase

/-!
An ordinary stationary detector with no phase gate. A long common
controller word certifies the phase. Its internal evolution excludes
an early or late match even if both exteriors are entirely free.
-/
namespace Rule30.Sensor

private def evolve (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 =>
    let z := evolve v n
    z ^^^ ((z <<< 1) ||| (z <<< 2))

set_option maxRecDepth 8000
private def index (a : Bool) (t : Nat) :=
  let digits : Nat := if a then
    0x445001301105011100060001000210020011103320120400200010322001024101220010100020011100002000010010010311121101100025002000000100010302123400112210000010101901400211131020025030030211001100
    else
    0x12001052100120323112100210020212341000010100001110000200001000632301221213030100052020000220130154060331101131001041380000100010302123400112210000011020201400211131020025030030211001100
  (digits >>> (4*t))%16

set_option maxHeartbeats 2000000 in
private theorem test_phase : ∀ a : Bool, ∀ t : Fin 186,
    let i := index a t.val
    let d := t.val+1
    2*d+i<380 ∧ (evolve (pattern a) d).testBit (2*d+i)≠
      (pattern a).testBit (d+i) := by decide +kernel

variable {x : Row} {a b : Bool} {t : Nat}

private theorem cone (p : Phase x a) (d i : Nat) (lo : 2*d≤i) (hi : i<380) :
    run x d (↑d-i)=(evolve (pattern a) d).testBit i := by
  induction d generalizing i with
  | zero => simpa [run,evolve] using p i hi
  | succ d ih =>
    rw [run,step,show ↑(d+1:Nat)-↑i-1=↑d-(i:Int) by omega,
      show ↑(d+1:Nat)-(i:Int)=↑d-↑(i-1:Nat) by omega,
      show (d:Int)-↑(i-1:Nat)+1=↑d-↑(i-2:Nat) by omega,
      ih _ (by omega) hi,ih (i-1) (by omega) (by omega),
      ih (i-2) (by omega) (by omega),evolve,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      decide_eq_true (by omega : 1≤i),decide_eq_true (by omega : 2≤i)]
    rfl

theorem unique (p : Phase x a) (d : Nat) (pos : 0<d) (bound : d≤186) :
    ¬Phase (run x d) a := by
  intro q
  obtain ⟨hi,diff⟩ := test_phase a ⟨d-1,by omega⟩
  dsimp only at hi diff
  rw [Nat.sub_add_cancel pos] at hi diff
  apply diff
  rw [←cone p d _ (by omega) hi,show (d:Int)-↑(2*d+index a (d-1):Nat)= -↑(d+index a (d-1):Nat) by omega]
  exact q _ (by omega)

theorem apart {s t : Nat} (p : Phase (run x s) a) (q : Phase (run x t) a)
    (le : s≤t) (close : t≤s+186) : t=s := by
  by_cases eq : t=s
  · exact eq
  apply (unique p (t-s) (by omega) (by omega)).elim
  rw [←run_add,Nat.add_sub_of_le le]
  exact q

theorem Ready.phase_iff (h : Ready x a b) (t : Nat) :
    Phase (run x t) a ↔ ∃ n, t=373*n+6 := by
  constructor
  · intro q
    by_cases early : t<6
    · have := apart q (h.sync 0) (by omega) (by omega)
      omega
    let n := (t-6)/373
    by_cases close : t≤373*n+6+186
    · exact ⟨n,apart (h.sync n) q (by unfold n;omega) close⟩
    exact ⟨n+1,(apart q (h.sync (n+1)) (by unfold n at *;omega)
      (by unfold n at *;omega)).symm⟩
  rintro ⟨n,rfl⟩
  exact h.sync n

def alarm (a : Bool) : Detector :=
  ⟨-379,List.ofFn (fun i : Fin 381 => if i.val=380 then true else
    (pattern a).testBit (379-i.val)),by simp⟩

theorem fires : (alarm a).fires x ↔ Phase x a ∧ x 1=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨380,by simp [alarm]⟩⟩
    intro i hi
    have e := h ⟨379-i,by simp [alarm];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,
      if_neg (by omega : 379-i≠380),show 379-(379-i)=i by omega,
      show (-379:Int)+↑(379-i:Nat)= -↑i by omega] at e
    exact e
  rintro ⟨p,q⟩ i
  have h := i.isLt
  simp only [alarm,List.length_ofFn] at h
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i eq
    rw [eq]
    exact q
  rw [show (-379:Int)+↑i.val= -↑(379-i.val:Nat) by omega]
  exact p _ (by omega)

theorem Ready.reports (h : Ready x a b) (t : Nat) :
    (alarm a).fires (run x t) ↔ ∃ n, t=373*n+6 ∧ reading x n=true := by
  rw [fires,h.phase_iff]
  constructor
  · rintro ⟨⟨n,rfl⟩,q⟩
    exact ⟨n,rfl,((h.loop n).1.symm.trans q)⟩
  rintro ⟨n,rfl,q⟩
  exact ⟨⟨n,rfl⟩,(h.loop n).1.trans q⟩

theorem Ready.persistent (h : Ready x true b) (hit : (alarm true).fires (run x t)) (r : Nat) :
    (alarm true).fires (run x (t+373*r)) := by
  obtain ⟨n,rfl,e⟩ := (h.reports _).mp hit
  exact (h.reports _).mpr ⟨n+r,by omega,h.latched e (by omega)⟩

end Rule30.Sensor
