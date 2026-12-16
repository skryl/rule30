import Rule30.PentaTollEastStrikeGridFifoOrderLift

/-! A single certificate for [1010,000]. The head uses the same
three absolute sites as Growth. The plate has no false positives,
including at skipped slots and after the terminal changeover. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 740

def atlas (w : Word) := job (compile w)
def encoding := Spool.code atlas

theorem built (w : Word) : encoding.row w=(job (compile w)).row :=
  Spool.installed w (valid (compile w)) (Spool.enough _).2.2

theorem east (w : Word) (i : Int) (l : 8≤i) :
    encoding.row w i=decide (i=8) := by rw [built,Spool.Job.east _ _ l]

theorem arrived (w : Word) :
    Journey (config (finalPhase w) (finalTape w)) ((job (compile w)).slot (compile w).length) := by
  have f := (compiled w).2
  cases e : verdict w
  · rw [(dead w).mp e]
    exact exhausted (f.trans e) _
  obtain ⟨a,n,l,d⟩ := active w e
  obtain ⟨m,z⟩ := Nat.exists_eq_add_of_le (show 1≤2*n by omega)
  rw [a,d,twiceWord,z,Nat.add_comm 1]
  exact sustain (f.trans e) m

theorem initialized (w : Word) :
    Journey (CTS.initial program w) (encoding.row w) := by
  rw [built]
  have h := printed (compile w)
  have z := pathToEnd w
  rw [←(compiled w).1] at z
  have a := arrived w
  cases w with
  | nil => exact a
  | cons b v =>
    rw [commonPrefix b v] at h z
    exact h.fromStart rfl z a

def certificate : CTS.Certificate program where
  encoding := encoding
  detector := Plate.alarm
  sim := simulation
  init := initialized

theorem correct (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ Plate.alarm.eventually (encoding.row w) :=
  certificate.correct w

theorem occurrences (w : Word) (t : Nat) :
    Plate.alarm.fires (run (encoding.row w) t) ↔ verdict w=false ∧
      ∃k,(compile w).length≤k ∧ k<(atlas w).size ∧ t=524288*k+69537 := by
  rw [built,exactTimes,(compiled w).2]
  rfl

theorem halts (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ verdict w=false := by
  rw [correct]
  constructor
  · rintro ⟨t,h⟩
    exact ((occurrences _ _).mp h).1
  intro l
  exact ⟨_,(occurrences _ _).mpr ⟨l,_,Nat.le_refl _,(bound _).1,rfl⟩⟩

theorem firstAlarm (w : Word) (h : Halts CTS.next CTS.halted (CTS.initial program w)) :
    let x := encoding.row w
    let t := 524288*(compile w).length+69537
    Plate.alarm.fires (run x t) ∧ Still x t := by
  refine ⟨(occurrences w _).mpr ⟨(halts _).mp h,_,Nat.le_refl _,(bound _).1,rfl⟩,?_⟩
  intro t l u
  obtain ⟨_,j,a,_,d⟩ := (occurrences w _).mp u
  omega

theorem visited {c : CTS.Config program} {x : Row} (h : Journey c x) (n : Nat)
    (l : ∀j,j<n → ¬CTS.halted (iterateSource CTS.next c j)) :
    ∃t,n≤t ∧ Still x t ∧ Journey (iterateSource CTS.next c n) (run x t) := by
  induction n generalizing c x with
  | zero => exact ⟨0,Nat.le_refl _,fun _ z => False.elim (by omega),h⟩
  | succ n ih =>
    obtain ⟨d,u,a,s⟩ := simulation.advance h (l 0 (by omega))
    obtain ⟨e,k,r,t⟩ := ih (c:=CTS.next c) (x:=run x d) a (fun j b => l (j+1) (by omega))
    exact ⟨d+e,by omega,Still.add s r,by rw [run_add];exact t⟩

theorem heads (w : Word) (n : Nat) (l : ∀j,j≤n →
    ¬CTS.halted (iterateSource CTS.next (CTS.initial program w) j)) :
    ∃t,n≤t ∧ Still (encoding.row w) t ∧
      Growth.read (run (encoding.row w) t)=
        (iterateSource CTS.next (CTS.initial program w) n).tape.headD false := by
  obtain ⟨t,a,b,c⟩ := visited (initialized w) n (fun j u => l j (by omega))
  exact ⟨t,a,b,head c (l _ (Nat.le_refl _))⟩

theorem periods :
    encoding.left.bits.length=728 ∧ encoding.right.bits=[false] := by
  simp only [encoding,Spool.code,Anchor.encode,HiddenTile.Siren.period,List.length_ofFn]
  exact ⟨trivial,trivial⟩

theorem difference (v : Word) (i : Int) :
    encoding.row (false::v) i≠encoding.row (true::v) i ↔ i=7 := by
  rw [built,built]
  have l : (compile (false::v)).length=(compile (true::v)).length := by
    rw [commonPrefix false v,commonPrefix true v,List.length_cons,List.length_cons]
  have s : (job (compile (false::v))).stock 0=(job (compile (true::v))).stock 0 := by
    change Spool.roll controller (plan (compile (false::v))) 0 (Spool.limit (compile (false::v)).length-0)=
      Spool.roll controller (plan (compile (true::v))) 0 (Spool.limit (compile (true::v)).length-0)
    rw [l,share]
  have f (b : Bool) : (job (compile (b::v))).state 0=Stem.packet b false := by
    change state false (compile (b::v)) 0=_
    rw [commonPrefix]
    rfl
  rw [Spool.Job.row,Spool.Job.row,s,f,f,Spool.plant,Spool.plant]
  by_cases a : i<0
  · simp [a,show i≠7 by omega]
  by_cases g : i<8
  · rw [if_neg a,if_neg a,if_pos g,if_pos g]
    have z : ∀j : Fin 8,
        ((Two.Feedback.Five.packet (Stem.packet false false)).testBit j.val≠
         (Two.Feedback.Five.packet (Stem.packet true false)).testBit j.val ↔ j.val=7) :=
      by decide +kernel
    exact (z ⟨i.toNat,by omega⟩).trans (by change i.toNat=7 ↔ i=7;omega)
  simp [a,g,show i≠7 by omega]

def aliveWord := [false,false,false,true,true]
def deadWord := [false,false,true,true,false]

theorem orderMatters :
    firstBits aliveWord=V++U ∧ firstBits deadWord=U++V ∧
    secondBits aliveWord=U++U ∧ secondBits deadWord=V++V ∧
    ¬Plate.alarm.eventually (encoding.row aliveWord) ∧ Plate.alarm.eventually (encoding.row deadWord) := by
  rw [←correct,←correct,halts,halts]
  decide +kernel

theorem firstBitMatters :
    Plate.alarm.eventually (encoding.row [false,false]) ∧ ¬Plate.alarm.eventually (encoding.row [true,false]) := by
  rw [←correct,←correct,halts,halts]
  decide +kernel

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
